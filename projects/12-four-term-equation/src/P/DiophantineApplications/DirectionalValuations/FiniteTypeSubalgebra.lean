import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace finiteTypeSubalgebra

theorem xEqHahnSeries {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem finitePlaceMaximalIdealInjEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (ho : primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', hl, ho]

theorem primrecSuccEqZero_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) :
    primrecSucc (S.w d g) = 0 := by
  by_contra hNeInProof
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNeInProof)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem yIdentity_95 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (Y : Γ) (hY : Y ≠ 0) (subgroupZMod_3 : primrecSucc Y = 0)
    (f : S.Dir → Γ) (rEqZero : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, logLeNatAbs (f d) = logLeNatAbs Y)
    (g : F) (hg0 : g ≠ 0) (hgl : logLeNatAbs (S.finsuppStrictBound g) = logLeNatAbs Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, logLeNatAbs (S.w d g) = logLeNatAbs (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ primrecSucc (f d) := fun d => by
    have := (valuationIffComap (rEqZero d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, primrecSucc (f d) ≤ primrecSucc (S.w d g) := fun d => (valuationIffComap (hw0 d) (rEqZero d) (hwl d)).mp (hg d)
  have h3 := primrecSuccEqZero_5 S g (fun d => le_trans (h1 d) (h2 d)) d
  exact finitePlaceMaximalIdealInjEq (rEqZero d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem neron {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q))
    (hx : ∀ d, X ^ 2 ≤ xi2 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    PostCarrier D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem maxIdentity_116 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem oneIdentity_302 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem algebraMapIdentity_359 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem mulIdentity_1394 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentityMapMulEq_5 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := mulIdentity_1394 a ζ q
  have hw : ∀ i, w (subMemSubmodule a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (subMemSubmodule a ζ q i)) (Finset.mem_univ _)

theorem algebraMapIdentity_513 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := mulIdentity_1394 a (algebraMap K F z) q
  have hD : ∀ i, D (subMemSubmodule a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, algebraMapIdentity_359]
  have hw : ∀ i j, w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) i j) = w (coordinateWronskian D a (σ i) (σ j)) :=
    fun i j => by
    have e : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) i j = c i * c j * coordinateWronskian D a (σ i) (σ j) := by
      unfold coordinateWronskian
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold maxWronskianRatio
  rw [mulIdentityMapMulEq_5 w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem subIdentity_242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D b j i = - coordinateWronskian D b i j := by
  unfold coordinateWronskian; ring


theorem maxBound_70 {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem maxBound_55 {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem addLtG {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem mBound_47 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h8Impl : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (hm2Impl : w (coordinateWronskian D b 0 2) ≤ m) (hMBound : w (coordinateWronskian D b 1 3) ≤ m)
    (i j : Fin 4) : w (coordinateWronskian D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have hPowEqPowPos_6 : 0 < n ^ 7 := pow_pos hn 7
  have hPowEqPowLePowLeft_45 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have hDetFinThree : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp hDetFinThree).resolve_left h8Impl
  have tendstoGtAtTop : b 3 ^ 7 * coordinateWronskian D b 0 3 = b 1 ^ 7 * coordinateWronskian D b 0 1 + b 2 ^ 7 * coordinateWronskian D b 0 2 := by
    unfold coordinateWronskian; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * coordinateWronskian D b 1 2 = b 0 ^ 7 * coordinateWronskian D b 1 0 + b 3 ^ 7 * coordinateWronskian D b 1 3 := by
    unfold coordinateWronskian; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * coordinateWronskian D b 2 3 = b 1 ^ 7 * coordinateWronskian D b 2 1 - b 0 ^ 7 * coordinateWronskian D b 2 0 := by
    unfold coordinateWronskian; linear_combination b 2 * hS - D (b 2) * heq
  have mulIdentity_5 : b 2 * coordinateWronskian D b 0 1 = b 0 * coordinateWronskian D b 2 1 - b 1 * coordinateWronskian D b 2 0 := by
    unfold coordinateWronskian; ring
  have hp : ∀ i j, w (coordinateWronskian D b j i) = w (coordinateWronskian D b i j) := fun i j => by
    rw [subIdentity_242, Valuation.map_neg]
  have hs : ∀ i j, w (coordinateWronskian D b i j) ≤ m → w (coordinateWronskian D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ max (μ ^ 7 * w (coordinateWronskian D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right hMBound _
  have e2 : n * w (coordinateWronskian D b 0 1) ≤ μ * max (w (coordinateWronskian D b 1 2)) m := by
    have h := congrArg w mulIdentity_5
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 hm2Impl)
  have h01Impl : w (coordinateWronskian D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (coordinateWronskian D b 1 2) ≤ w (coordinateWronskian D b 0 1) := by
      have h : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ n ^ 7 * w (coordinateWronskian D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left hPowEqPowLePowLeft_45 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h hPowEqPowPos_6
    have hp0 : 0 < w (coordinateWronskian D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (coordinateWronskian D b 0 1) ≤ μ * w (coordinateWronskian D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (coordinateWronskian D b 1 2) ≤ m := by
    have h : n ^ 7 * w (coordinateWronskian D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' hPowEqPowLePowLeft_45 h01Impl) le_rfl)
    exact le_of_mul_le_mul_left h hPowEqPowPos_6
  have hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ m := by
    have h := congrArg w tendstoGtAtTop
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (coordinateWronskian D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hPowEqPowLePowLeft_45) h01Impl
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right hm2Impl _
    exact le_of_mul_le_mul_left h' hPowEqPowPos_6
  have h23 : w (coordinateWronskian D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (coordinateWronskian D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans hPowEqPowLePowLeft_45) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans hPowEqPowLePowLeft_45) hm2Impl
    exact le_of_mul_le_mul_left h' hPowEqPowPos_6
  have hd : ∀ i, w (coordinateWronskian D b i i) ≤ m := fun i => by simp [coordinateWronskian]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact h01Impl | exact h12 | exact hAddNeZero_2 | exact h23 | exact hm2Impl | exact hMBound
    | exact hs _ _ h01Impl | exact hs _ _ h12 | exact hs _ _ hAddNeZero_2 | exact hs _ _ h23
    | exact hs _ _ hm2Impl | exact hs _ _ hMBound

theorem zeroLtIffMulLtOfLtOneLeft (t X M T p prodEqMul maxLeMaxRightMap A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (prodEqMul ^ 2) = X) (hR : ¬ (p < M * T ∧ prodEqMul < M * T))
    (h1 : prodEqMul ^ 2 ≤ max (t * X) (M * T * p)) (h2 : maxLeMaxRightMap ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * maxLeMaxRightMap ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * prodEqMul ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left hClosedBallMembership ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have hMulEqBy_226 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have hm2Impl : prodEqMul ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX hMulEqBy_226)
  have hMBound : maxLeMaxRightMap ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX hMulEqBy_226)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (prodEqMul ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt hm2Impl)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) hm2Impl.le)
  have hCoeffMemComap : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) hMBound.le) hc))
  have hpB : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) hm2Impl.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt hCoeffMemComap hpB
  exact absurd hXe (ne_of_lt h)

theorem matrixDetFinThreeEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 = scaledDifferentialMinor D δ b 2 := by
  simp only [scaledDifferentialMinor]
  congr 1
  simp only [deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem subIdentity_189 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 = - scaledDifferentialMinor D δ b 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem subIdentity_245 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 = - scaledDifferentialMinor D δ b 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem valuationNeZeroIff {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D b) (h8Impl : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : firstPairValuationRatio w b < 1)
    (hR : ¬ ToMultisetCondition D w δ b) (hx : max (firstWronskianRatio D w b * maxWronskianRatio D w b) (scaledMinorValuationRatio D w δ b 2 ^ 2) = X)
    (hn : univSup_4 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, hNeInProof, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hNeInProof i)
  obtain ⟨n, hnA⟩ : ∃ n, maxCoordinateValuation w b = n := ⟨_, rfl⟩
  obtain ⟨μ, hFinrankEqRpowInvNatCastPow⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := hFinrankEqRpowInvNatCastPow ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := hFinrankEqRpowInvNatCastPow ▸ le_max_right _ _
  have hLeTransIdentity := maxIdentity_116 w b
  rw [hnA, hFinrankEqRpowInvNatCastPow] at hLeTransIdentity
  have hb0Impl : w (b 0) ≤ n := hLeTransIdentity ▸ le_max_of_le_left h0
  have hn0Impl : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) hb0Impl
  have hem : firstPairValuationRatio w b = μ / n := by unfold firstPairValuationRatio; rw [hnA, hFinrankEqRpowInvNatCastPow]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ hn0Impl, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hLeTransIdentity; exact absurd hLeTransIdentity (ne_of_gt hμ)
    · rw [h] at hLeTransIdentity; exact hLeTransIdentity.symm
  have hValuationIdentity_22 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (addLtG w _ _ _ _ (hValuationIdentity_22 1 (lt_of_le_of_lt h1 hμ))
      (hValuationIdentity_22 2 hl) (hValuationIdentity_22 0 (lt_of_le_of_lt h0 hμ))))
  have valuationIdentity_252 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (addLtG w _ _ _ _ (hValuationIdentity_22 0 (lt_of_le_of_lt h0 hμ))
      (hValuationIdentity_22 3 hl) (hValuationIdentity_22 1 (lt_of_le_of_lt h1 hμ))))
  have hv2Impl : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have hOneIdentity_14 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, valuationIdentity_252]
  have hsmImpl : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hs2Impl : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hEquivIdentity : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, valuationIdentity_252, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have hValuationIdentity_77 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, valuationIdentity_252, div_self hn0Impl.ne']
  have hValuationIdentity_125 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, valuationIdentity_252, div_self hn0Impl.ne']
  have hT : ∀ i j, w (coordinateWronskian D b i j) / n ^ 2 ≤ maxWronskianRatio D w b := fun i j => by
    unfold maxWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (coordinateWronskian D b 0 1) / n ^ 2 = firstWronskianRatio D w b := by unfold firstWronskianRatio; rw [hnA]
  have hp' : w (coordinateWronskian D b 1 0) / n ^ 2 = firstWronskianRatio D w b := by
    rw [subIdentity_242, Valuation.map_neg, hp]
  have hm2Impl : w (scaledDifferentialMinor D δ b 2) / n ^ 3 = scaledMinorValuationRatio D w δ b 2 := by unfold scaledMinorValuationRatio; rw [hnA]
  have hMBound : w (scaledDifferentialMinor D δ b 3) / n ^ 3 = scaledMinorValuationRatio D w δ b 3 := by unfold scaledMinorValuationRatio; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => hsmImpl _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold univSup_4 at hn
  have hk : ∀ k, derivativeInProof_2 D w δ (equivPermLam k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k b)) (Finset.mem_univ k)) hn
  have hAlgebraMapNeMapNeZero : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have hIfPosIdentity : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have hNatDegreeIdentity_14 : μ ≤ n := hμ.le
  have pairIdentity : w (b 2 * equivPerm_8 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show equivPermLam 0 b = b from rfl] at h
    unfold derivativeInProof_2 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false hAlgebraMapNeMapNeZero), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * equivPerm_8 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show equivPermLam 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : maxCoordinateValuation w ![b 1, b 0, b 3, b 2] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_right (max_le (h1.trans hNatDegreeIdentity_14) (h0.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from hIfPosIdentity)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from valuationIdentity_252))] at h
    rwa [map_mul, valuationIdentity_252]
  have f2 : w (b 2 * equivPerm_6 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show equivPermLam 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : maxCoordinateValuation w ![b 2, b 3, b 0, b 1] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_left (max_le (h0.trans hNatDegreeIdentity_14) (h1.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have f3Impl : w (b 3 * equivPerm_6 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show equivPermLam 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : maxCoordinateValuation w ![b 3, b 2, b 1, b 0] = n := by
      rw [maxIdentity_116]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, valuationIdentity_252, max_self, max_eq_left (max_le (h1.trans hNatDegreeIdentity_14) (h0.trans hNatDegreeIdentity_14))]
    unfold derivativeInProof_2 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from valuationIdentity_252))]
      at h
    rwa [map_mul, valuationIdentity_252]
  have hb2 := hNeInProof 2
  have coeffInProof_53 := hNeInProof 3
  have expSymElim : b 2 * equivPerm_8 D δ b = (b 0 / b 2) ^ 7 * (scaledDifferentialMinor D δ b 2 / b 2 ^ 3) ^ 2 +
      coordinateWronskian D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (coordinateWronskian D b 0 1 / b 2 ^ 2) +
      eighthPowerDifference b / b 2 ^ 8 * (b 0 / b 2) * (coordinateWronskian D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold equivPerm_8; field_simp; ring
  have SubDegCondition : b 3 * equivPerm_8 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      coordinateWronskian D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (coordinateWronskian D b 1 0 / b 3 ^ 2) +
      eighthPowerDifference ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (coordinateWronskian D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show equivPerm_8 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * scaledDifferentialMinor D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      coordinateWronskian D b 0 2 * (b 3 ^ 8 * b 2 * coordinateWronskian D b 1 0 + eighthPowerDifference ![b 1, b 0, b 3, b 2] * b 1 * coordinateWronskian D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have countInProof : b 2 * equivPerm_6 D δ ![b 2, b 3, b 0, b 1] = (scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (coordinateWronskian D b 3 1 / b 2 ^ 2) * (coordinateWronskian D b 0 1 / b 2 ^ 2) := by
    rw [show equivPerm_6 D δ ![b 2, b 3, b 0, b 1] = (scaledDifferentialMinor D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have matrixFromBlocks : b 3 * equivPerm_6 D δ ![b 3, b 2, b 1, b 0] = (scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (coordinateWronskian D b 2 0 / b 3 ^ 2) * (coordinateWronskian D b 1 0 / b 3 ^ 2) := by
    rw [show equivPerm_6 D δ ![b 3, b 2, b 1, b 0] = (scaledDifferentialMinor D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * coordinateWronskian D b 2 0 * coordinateWronskian D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : scaledMinorValuationRatio D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * maxWronskianRatio D w b * firstWronskianRatio D w b) := by
    have g := maxBound_70 w _ _ _ _ f2 countInProof
    rw [map_pow, hv2Impl, matrixDetFinThreeEq_3, hm2Impl] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hValuationIdentity_77, one_mul, hv2Impl, hv2Impl, hp]
    exact mul_le_mul_left (mul_le_mul' (hs2Impl 0 h0) (hT 3 1)) _
  have e3Impl : scaledMinorValuationRatio D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * maxWronskianRatio D w b * firstWronskianRatio D w b) := by
    have g := maxBound_70 w _ _ _ _ f3Impl matrixFromBlocks
    rw [map_pow, hOneIdentity_14, subIdentity_189, Valuation.map_neg, hMBound] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, hValuationIdentity_125, one_mul, hOneIdentity_14, hOneIdentity_14, hp']
    exact mul_le_mul_left (mul_le_mul' (hEquivIdentity 1 h1) (hT 2 0)) _
  have hAlgebraMapIdentity_28 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ maxWronskianRatio D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * maxWronskianRatio D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (coordinateWronskian D b 1 3) / n ^ 2 * firstWronskianRatio D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * scaledMinorValuationRatio D w δ b 2 ^ 2) ((μ / n) ^ 9 * maxWronskianRatio D w b ^ 2)) := by
    have g := maxBound_55 w _ _ _ _ _ pairIdentity expSymElim
    rw [map_mul, map_mul, hValuationIdentity_77, mul_one, hv2Impl, hv2Impl, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hv2Impl, hm2Impl]
      exact mul_le_mul_left (pow_le_pow_left' (hs2Impl 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, hv2Impl]
      exact hAlgebraMapIdentity_28 _ _ _ (hbe _ _ h0 h1) (hs2Impl 0 h0) (by rw [hv2Impl]; exact hT 1 3)
  have eA : w (coordinateWronskian D b 0 2) / n ^ 2 * firstWronskianRatio D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * scaledMinorValuationRatio D w δ b 3 ^ 2) ((μ / n) ^ 9 * maxWronskianRatio D w b ^ 2)) := by
    have g := maxBound_55 w _ _ _ _ _ f1 SubDegCondition
    rw [map_mul, map_mul, hValuationIdentity_125, mul_one, hOneIdentity_14, hOneIdentity_14, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, hOneIdentity_14, subIdentity_245, Valuation.map_neg, hMBound]
      exact mul_le_mul_left (pow_le_pow_left' (hEquivIdentity 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, hOneIdentity_14]
      exact hAlgebraMapIdentity_28 _ _ _ (hbe _ _ h1 h0) (hEquivIdentity 1 h1) (by rw [hOneIdentity_14]; exact hT 0 2)
  have hTm : maxWronskianRatio D w b ≤ max (w (coordinateWronskian D b 0 2) / n ^ 2) (w (coordinateWronskian D b 1 3) / n ^ 2) := by
    unfold maxWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact mBound_47 D w b heq h8Impl μ n _ h0 h1 hμ h2n valuationIdentity_252 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold ToMultisetCondition at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact zeroLtIffMulLtOfLtOneLeft _ X (μ / n) (maxWronskianRatio D w b) (firstWronskianRatio D w b) (scaledMinorValuationRatio D w δ b 2) (scaledMinorValuationRatio D w δ b 3) _ _ ht
    hM hX hx hR e2 e3Impl eA eB hTm

theorem algebraMapLtOne_36 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.finsuppStrictBound (algebraMap K F z) = 1 := oneIdentity_302 _ _ hz'
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h8Impl : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, residueEqZero_2⟩ := ho
  unfold xi2 at hxi
  unfold padicIntIffValuation at residueEqZero_2
  rw [dif_neg hnR, dif_pos hex] at hxi residueEqZero_2
  rw [← algebraMapIdentity_513 D S.finsuppStrictBound a z hζ hex.choose] at hxi
  have aevalElim_16 := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hz' hs hex.choose).1
  exact valuationNeZeroIff D S.finsuppStrictBound S.δ0 _ X aevalElim_16 h8Impl h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) residueEqZero_2

theorem mulEqAdd_178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (hEa : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (detFinThree_13 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * deletedCoordinateMinor D a b j = s * (E j * deletedCoordinateMinor D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * coordinateWronskian D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEa + (-a 2*b 3 + a 3*b 2) * detFinThree_13
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * hEa + (-a 1*b 3 + a 3*b 1) * detFinThree_13
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEa + (-a 1*b 2 + a 2*b 1) * detFinThree_13
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * hEa + (-a 2*b 3 + a 3*b 2) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEa + (a 0*b 3 - a 3*b 0) * detFinThree_13
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * hEa + (a 0*b 2 - a 2*b 0) * detFinThree_13
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * hEa + (a 1*b 3 - a 3*b 1) * detFinThree_13
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * hEa + (a 0*b 3 - a 3*b 0) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEa + (-a 0*b 1 + a 1*b 0) * detFinThree_13
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * hEa + (-a 1*b 2 + a 2*b 1) * detFinThree_13
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * hEa + (-a 0*b 2 + a 2*b 0) * detFinThree_13
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * hEa + (-a 0*b 1 + a 1*b 0) * detFinThree_13
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [coordinateWronskian]⟩

theorem existsFinCasesInl {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ equivPermLam k a = a ∘ σ ∧
      (scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a k ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [equivPermLam])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, existsFrameFlat]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem unfoldLeAntisymmEq_54 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem powIdentity_519 (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1716 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D a)
    (hlt : maxWronskianRatio D w a < maxScaledMinorRatio D w δ a) : maxScaledMinorRatio D w δ a ^ 2 ≤ univSup_4 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have hNLeP : ∀ n : ℕ, 0 < maxCoordinateValuation w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n inlInr)
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hMvPolynomialIdentity_9 : w (a i0) = maxCoordinateValuation w a := hi0Impl.symm
  obtain ⟨j0Impl, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (scaledMinorValuationRatio D w δ a)
  have hToNatEqToNatOfNonneg : w (scaledDifferentialMinor D δ a j0Impl) = maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 := by
    have h : maxScaledMinorRatio D w δ a = scaledMinorValuationRatio D w δ a j0Impl := hj0
    rw [h, scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
  have hplImpl : ∀ k l, w (coordinateWronskian D a k l) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    intro k l
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have e3Impl : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have hwE : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, e3Impl]
  have hEa : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, e3Impl]; linear_combination hs.eq
  have detFinThree_13 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, e3Impl]
    have h8Impl : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h8Impl with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have hOneBound_37 : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordinateValuation w a ^ 8 := by
    have hidImpl : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [hidImpl]
    have hP := w.map_sub_le (hOneBound_37 0) (hOneBound_37 1)
    have hR := w.map_sub_le (hOneBound_37 0) (hOneBound_37 2)
    have hMapSubLeIdentity := w.map_sub_le (w.map_sub_le (w.map_add_le (hOneBound_37 0) (hOneBound_37 3)) (hOneBound_37 1)) (hOneBound_37 2)
    have hLogIdentity_13 : maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hP hR
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hMapSubLeIdentity (hOneBound_37 3)
  have hCardEqBy_4 : w Y ≤ maxCoordinateValuation w a ^ 8 := by
    have hRLeA := (arithmeticAllDegreesForm K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans hRLeA (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, ht1Impl, hidImpl⟩ := mulEqAdd_178 D a (δ ∘ a) E hEa detFinThree_13 i0 j0Impl
  have hMulEqAdd_21 : E i0 * scaledDifferentialMinor D δ a j0Impl = s * (E j0Impl * scaledDifferentialMinor D δ a i0) + t * (Y * coordinateWronskian D a k l) := by
    simp only [scaledDifferentialMinor]
    rw [e0, e1, e2, e3Impl] at hidImpl
    simp only [Function.comp_apply] at hidImpl
    rw [hY]
    linear_combination 4 * hidImpl
  have hsvImpl : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases ht1Impl with rfl | rfl <;> simp
  have hlhs : w (E i0 * scaledDifferentialMinor D δ a j0Impl) = maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
    rw [map_mul, hwE, hMvPolynomialIdentity_9, hToNatEqToNatOfNonneg]
  have hPowEqBy_645 : w (t * (Y * coordinateWronskian D a k l)) ≤ maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' hCardEqBy_4 (hplImpl k l)
  have hstrict : maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) <
      maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
    rw [powIdentity_519]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (hNLeP 3)) (hNLeP 7)
  have hkeyImpl : maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 ≤ w (scaledDifferentialMinor D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E j0Impl * scaledDifferentialMinor D δ a i0)) < maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := by
      rw [map_mul, hsvImpl, one_mul, map_mul, hwE]
      calc w (a j0Impl) ^ 7 * w (scaledDifferentialMinor D δ a i0) ≤ maxCoordinateValuation w a ^ 7 * w (scaledDifferentialMinor D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle j0Impl) 7) zero_le'
        _ < maxCoordinateValuation w a ^ 7 * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) := mul_lt_mul_of_pos_left hcon (hNLeP 7)
    have h2' := w.map_add (s * (E j0Impl * scaledDifferentialMinor D δ a i0)) (t * (Y * coordinateWronskian D a k l))
    rw [← hMulEqAdd_21, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt hPowEqBy_645 hstrict)))
  obtain ⟨σ, algebraMapInProof_146, rangeConsConsEmpty, existsDenCast, hmi⟩ := existsFinCasesInl D δ a i0
  have hb : maxCoordinateValuation w (equivPermLam i0 a) = maxCoordinateValuation w a := by rw [existsDenCast]; exact unfoldLeAntisymmEq_54 w a σ rangeConsConsEmpty
  have hb0Impl : w (equivPermLam i0 a 0) = maxCoordinateValuation w (equivPermLam i0 a) := by
    rw [hb, existsDenCast, Function.comp_apply, algebraMapInProof_146, hMvPolynomialIdentity_9]
  have hPowEqBy_549 : maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3 ≤ w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact hkeyImpl
    · rw [Valuation.map_neg]; exact hkeyImpl
  have hbx : ∀ i, w (equivPermLam i0 a i) ≤ maxCoordinateValuation w a := fun i => by rw [existsDenCast]; exact hle (σ i)
  have hPowIdentity_495 : ∀ x y, w (coordinateWronskian D (equivPermLam i0 a) x y) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := fun x y => by
    rw [existsDenCast]; exact hplImpl (σ x) (σ y)
  have finsuppSingle_53 : w (equivPermLam i0 a 1 * equivPermLam i0 a 2 * coordinateWronskian D (equivPermLam i0 a) 1 3 * coordinateWronskian D (equivPermLam i0 a) 2 3) <
      w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (equivPermLam i0 a 1 * equivPermLam i0 a 2 * coordinateWronskian D (equivPermLam i0 a) 1 3 * coordinateWronskian D (equivPermLam i0 a) 2 3)
        ≤ maxCoordinateValuation w a * maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (hPowIdentity_495 1 3)) (hPowIdentity_495 2 3)
      _ = (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (hNLeP 3)) zero_le' two_ne_zero
      _ ≤ w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0) ^ 2 := pow_le_pow_left' hPowEqBy_549 2
  have hnuImpl : maxScaledMinorRatio D w δ a ^ 2 ≤ derivativeInProof_2 D w δ (equivPermLam i0 a) := by
    rw [derivativeInProof_2, if_pos hb0Impl, hb, equivPerm_6, map_div₀, w.map_add_eq_of_lt_left finsuppSingle_53,
      map_pow (w) (equivPermLam i0 a 0),
      hb0Impl, hb, ← mul_div_assoc, le_div_iff₀ (hNLeP 7)]
    calc maxScaledMinorRatio D w δ a ^ 2 * maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a * (maxScaledMinorRatio D w δ a * maxCoordinateValuation w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxCoordinateValuation w a * w (scaledDifferentialMinor D δ (equivPermLam i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' hPowEqBy_549 2)
  exact le_trans hnuImpl (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ i0))

theorem powIdentity_784 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dif_neg hR, dif_neg hE]
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) (maxWronskianRatio D S.finsuppStrictBound a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := powBoundInProof_1716 arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 a h2 S.subgroupEquivIdentity hs hlt
    have hN := ho.2.2
    rw [residueEqZero_2] at hN
    have hj0 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have hClosedBallMembership : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have hlt2 : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr hClosedBallMembership) h2)
    have h4 := pow_lt_pow_left₀ hlt2 zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem withZeroCoeLtCoeLt_5 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq h h' hl ho) (ne_of_lt hlt)
  · exact absurd (withZeroCoeLtCoeLt_5 h' h hl) (lt_asymm hlt)

theorem algebraMapEqOne_63 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h8Impl : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem nDistinct_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.finsuppStrictBound (a i))
  have hj' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.finsuppStrictBound (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have h0Impl : S.finsuppStrictBound (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.finsuppStrictBound (a i - a j) < S.finsuppStrictBound (a j) := hj' ▸ hO i j
  have h2 : logLeNatAbs (S.finsuppStrictBound (a i - a j)) < logLeNatAbs (S.finsuppStrictBound (a j)) :=
    ltTrichotomyAbsurdLt h0 h0Impl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    withZeroCoeLtCoeLt_5 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem oneIdentity_399 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : firstPairValuationRatio w b = 1 := by
  have hA : maxCoordinateValuation w b = N := by
    unfold maxCoordinateValuation
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold firstPairValuationRatio
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem nIdentity_50 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (subMemSubmodule a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (evalEqZero_3 ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [evalEqZero_3, ha, hζ]
  cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat, hf]

theorem algebraMapLtOne_46 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := nDistinct_5 S a hs.ne hO d
  rw [oneIdentity_399 (S.w d) _ N hN
    (nIdentity_50 (S.w d) a _ (algebraMapEqOne_63 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem zeroLtIffWithZeroLt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = primrecSucc γ')
    (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rcases lt_trichotomy (logLeNatAbs γ) (logLeNatAbs γ') with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq h h' hl ho) (ne_of_lt hlt)
  · exact absurd (zeroLtIffWithZeroLt h hl) (not_lt_of_gt hlt)

theorem existsMemEqSupUnivEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = maxCoordinateValuation (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply zeroLtIffWithZeroLt (by simpa using hak)
    rw [S.size, S.size]
    apply ltTrichotomyAbsurdLt_3 (by simpa using hz) (by simpa using hak)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
    rw [← hk']; exact hO j k
  have hs : maxCoordinateValuation (S.w d) a = S.w d (a k) := by
    unfold maxCoordinateValuation
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem powBoundInProof_1792 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4) (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a ζ q) < 1)
    (hR : ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, maxWronskianRatio D (S.w d) a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold xi2 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (maxScaledMinorRatio D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  set g := coordinateWronskian D a q.1 q.2 / (a q.1 * a q.2) with hg
  have hvalImpl : ∀ v : Valuation F Γ, (∀ i, v (a i) = maxCoordinateValuation v a) → v g ≤ maxWronskianRatio D v a := by
    intro v hvImpl
    rw [hg, map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.finsuppStrictBound g = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [hg, map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio]
    exact congrArg (· / maxCoordinateValuation S.finsuppStrictBound a ^ 2) hq.symm
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have hWdPos : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (hvalImpl (S.w d) (existsMemEqSupUnivEq_6 S a hO d)) (hle d)
    have h2 := (valuationIffComap (hWdPos d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.hPrimrecSuccEqZero] at h2
    exact h2
  have heq : S.w d g = maxWronskianRatio D S.finsuppStrictBound a :=
    finitePlaceMaximalIdealInjEq (hWdPos d) hY (by rw [S.size, hg0]) (by rw [primrecSuccEqZero_5 S g subgroupZMod_3 d, ← hg0, S.hPrimrecSuccEqZero])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact hvalImpl (S.w d) (existsMemEqSupUnivEq_6 S a hO d)

theorem tIdentity_26 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : maxCoordinateValuation v c = t := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem powLeNonnegative_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![coordinateWronskian D a 2 3, coordinateWronskian D a 1 3, coordinateWronskian D a 1 2] q.1) / t ^ 2 ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (subMemSubmodule a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz, ht]
  unfold pairedWronskianRatio
  rw [tIdentity_26 v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem notAlgebraMap_2 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = maxWronskianRatio D S.finsuppStrictBound a) (hgn : S.w d g ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) :
    ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold ToMultisetCondition at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := (pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [hAlgebraMapIdentity_127.1, hB] at hb
  have hz2 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hY0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr hY0Impl) hY
  have hm : maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a <
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have hm2Impl := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at hm2Impl
  exact absurd (lt_of_lt_of_le hm2Impl (le_trans hz2 hb)) (lt_irrefl _)

theorem algebraMapEqOne_31 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h8Impl : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem algebraMapInProof_108 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![coordinateWronskian D a 2 3 / (a 2 * a 3), coordinateWronskian D a 1 3 / (a 1 * a 3),
      coordinateWronskian D a 1 2 / (a 1 * a 2)] f) = maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro d q
  have ht' := existsMemEqSupUnivEq_6 S a hO d
  have hgeImpl := powLeNonnegative_4 D (S.w d) a z (maxCoordinateValuation (S.w d) a) (algebraMapEqOne_31 _ z hz) ht' q
  refine notAlgebraMap_2 pderivInProof_11 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) hgeImpl
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem yIdentity_56 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.finsuppStrictBound (algebraMap K F κ) = Y) (hg : S.finsuppStrictBound (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have hAlgebraMapEqValuation : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact finitePlaceMaximalIdealInjEq hAlgebraMapEqValuation (by simpa using hc0) (S.size _ _) (by rw [S.const, S.hPrimrecSuccEqZero])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr hAlgebraMapEqValuation
  apply zeroLtIffWithZeroLt hAlgebraMapEqValuation
  rw [S.size, S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hz) (by simpa using hc0) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
    (hκ ▸ hg)

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2

theorem univIdentity_101 {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem mapMulOneMulEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    maxCoordinateValuation w c = maxCoordinateValuation w a ∧ maxWronskianRatio D w c = maxWronskianRatio D w a := by
  have hvImpl : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (e i) (e j)) := by
    intro i j
    have h : coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (e i) (e j) := by
      simp only [coordinateWronskian, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : maxCoordinateValuation w c = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    simp only [hvImpl]
    exact univIdentity_101 e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  simp only [hp]
  exact univIdentity_101 (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))

theorem algebraMapIdentity_591 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have hDistLeO : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      hDistLeO hwz (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
  · exact mapMulOneMulEq_4 D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      hDistLeO hwz (by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])

theorem powStrictBound_53 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  have hNeInProof := hs.ne
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hNeInProof 0
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hXLeMax : X ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    have h : X ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hOneIdentity_12 : 0 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have hnuImpl : derivativeInProof_2 D S.finsuppStrictBound S.δ0 a ≤ univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold univSup_4
    exact Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a)) (Finset.mem_univ 0)
  have hLa : derivativeInProof_2 D S.finsuppStrictBound S.δ0 a = maxCoordinateValuation S.finsuppStrictBound a * S.finsuppStrictBound (equivPerm_6 D S.δ0 a) := by
    unfold derivativeInProof_2; rw [if_pos (hSqrtEqMulNonneg_3 0)]
  have coefficientNormInProof : S.finsuppStrictBound (equivPerm_6 D S.δ0 a * a 0) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [map_mul, hSqrtEqMulNonneg_3 0, mul_comm, ← hLa]
    calc derivativeInProof_2 D S.finsuppStrictBound S.δ0 a ≤ padicIntIffValuation D S.finsuppStrictBound S.δ0 a (algebraMap K F z) := residueEqZero_2 ▸ hnuImpl
      _ ≤ S.finsuppStrictBound 2 * X := ht.2.2.1
      _ ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := mul_le_mul' le_rfl hXLeMax
      _ < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := mul_lt_of_lt_one_left hOneIdentity_12 h2
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    intro i j
    rw [map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.finsuppStrictBound (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [hNeInProof 0]
    rw [e, map_div₀, hSqrtEqMulNonneg_3 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.finsuppStrictBound (x - 1) < 1 → S.finsuppStrictBound (y - 1) < 1 → S.finsuppStrictBound (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.finsuppStrictBound y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.finsuppStrictBound (by rwa [map_one] : S.finsuppStrictBound (y - 1) < S.finsuppStrictBound 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.finsuppStrictBound (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [hNeInProof 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have hr2Impl : S.finsuppStrictBound (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have hT2Impl : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (hplImpl 1 3) (hplImpl 2 3)) le_rfl
      _ < maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_right (by rw [← sq]; exact hOneIdentity_12) hr2Impl
      _ = maxWronskianRatio D S.finsuppStrictBound a ^ 2 := (sq _).symm
  have e : (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
      equivPerm_6 D S.δ0 a * a 0 + coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [equivPerm_6]
    field_simp [hNeInProof 0, hNeInProof 1, hNeInProof 2, hNeInProof 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ coefficientNormInProof hT2Impl

theorem addIdentity_1284 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    scaledDifferentialMinor D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    scaledDifferentialMinor D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    scaledDifferentialMinor D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem existsFinCasesSimpAll {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, scaledDifferentialMinor D δ (subMemSubmodule a ζ q) k = scaledDifferentialMinor D δ a j ∨ scaledDifferentialMinor D δ (subMemSubmodule a ζ q) k = -scaledDifferentialMinor D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := addIdentity_1284 D δ (subMemSubmodule a ζ (i, s))
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩ := addIdentity_1284 D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [g0Impl] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [g0Impl] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [continuousLinearMapInProof] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [continuousLinearMapInProof] <;> ring1)

theorem powStrictBound_120 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem powIdentity_866 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * scaledDifferentialMinor D δ a 1 - a 1 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 2 3 ∧
    a 0 ^ 7 * scaledDifferentialMinor D δ a 2 + a 2 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 1 3 ∧
    a 0 ^ 7 * scaledDifferentialMinor D δ a 3 + a 3 ^ 7 * scaledDifferentialMinor D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        coordinateWronskian D a 1 2 := by
  obtain ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩ := addIdentity_1284 D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [g0Impl, g1, coordinateWronskian]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [g0Impl, g2, coordinateWronskian]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [g0Impl, continuousLinearMapInProof, coordinateWronskian]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem subLtPow_2 {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N maxWronskianRatio : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : maxWronskianRatio ≠ 0) (h2 : v 2 < 1) (hM0Impl : v M0 ≤ maxWronskianRatio * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ maxWronskianRatio * N ^ 2) (hidImpl : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < maxWronskianRatio * N ^ 3 := by
  have hE : 0 < maxWronskianRatio * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have hE2Impl : 0 < maxWronskianRatio * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have extInProof_21 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (maxWronskianRatio * N ^ 2) = N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη hE2Impl)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := powStrictBound_120 v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM0Impl zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < maxWronskianRatio * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← hidImpl]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (maxWronskianRatio * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ extInProof_21).mp h3
  rcases hs with rfl | rfl
  · have e3Impl : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [e3Impl]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      hM0Impl zero_le) (mul_lt_of_lt_one_left hE h2)
  · have e3Impl : M - M0 = M + -1 * M0 := by ring
    rw [e3Impl]; exact hC

theorem algebraMapLtPow_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hvImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hm' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hvImpl 0]; simpa using hs.ne 0
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.finsuppStrictBound (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    have hxi := ho.2.1
    unfold xi2 at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold scaledMinorValuationRatio at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have hOneBound_37 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun i j =>
    powStrictBound_120 S.finsuppStrictBound _ _ _ (hvImpl i).le (hvImpl j).le (hO i j) 4 (by norm_num)
  have hPowEqZeroLe : ∀ i, S.finsuppStrictBound (a i ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun i => by rw [map_pow, hvImpl]
  have hc : S.finsuppStrictBound (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hPowEqZeroLe 1) (hPowEqZeroLe 2)) (hPowEqZeroLe 0)
  have hidImpl : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have he2Impl : S.finsuppStrictBound e ^ 2 < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    have hb : S.finsuppStrictBound e ^ 2 ≤ S.finsuppStrictBound 2 * max (S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 4)
        (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, hidImpl, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have hprodImpl : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      have := mul_lt_mul'' (hOneBound_37 0 1) (hOneBound_37 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have hNDistinct : 0 < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 4)
        (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hprodImpl h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.finsuppStrictBound e = 0
      · rw [he0, zero_pow two_ne_zero]; exact hNDistinct
      have h1 : S.finsuppStrictBound e ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
        have h3 : S.finsuppStrictBound e * S.finsuppStrictBound e ≤ S.finsuppStrictBound e * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have e4 : (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.finsuppStrictBound e ^ 2 ≤ (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8) := e4
        _ < S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity).1 a hs.eq
  rw [← hη, ← he] at hR1
  have hAlgebraMapEqBy_20 : S.finsuppStrictBound η < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact he2Impl
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    norm_num at h
    linear_combination h
  obtain ⟨i1Impl, i2Impl, i3Impl⟩ := powIdentity_866 D S.δ0 a hs.eq hd
  rw [← hη] at i1Impl i2Impl i3Impl
  have hplImpl : ∀ r s, S.finsuppStrictBound (coordinateWronskian D a r s) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro r s
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have pairInProof_27 : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (hvImpl 0) (hvImpl 1)
        (hO 1 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 2 3) (by rw [← i1Impl]; ring)
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (hvImpl 0) (hvImpl 2)
        (hO 2 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 1 3) (by rw [← i2Impl]; ring)
    · exact subLtPow_2 S.finsuppStrictBound (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (hvImpl 0) (hvImpl 3)
        (hO 3 0) hN hep h2 (hjm 0) hAlgebraMapEqBy_20 (hplImpl 1 2) (by rw [← i3Impl]; ring)
  have hallImpl : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 ∧
      S.finsuppStrictBound (-scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    intro j
    refine ⟨pairInProof_27 j, ?_⟩
    have e1 : -scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0 =
        -(scaledDifferentialMinor D S.δ0 a j - scaledDifferentialMinor D S.δ0 a 0) - 2 * scaledDifferentialMinor D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact pairInProof_27 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := existsFinCasesSimpAll D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(hallImpl j).1, (hallImpl j).2]

theorem mulStrictBound_38 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem mulStrictBound_12 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem oneStrictBound_44 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem oneBound_335 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem mulLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (oneBound_335 w hc) le_rfl) (by rwa [one_mul])

theorem powLtOne_6 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mulLtOne_7 w ih hc

theorem subLtOne_21 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem mulLtE_4 {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem subLtOne_27 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem subLtOne_14 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply oneStrictBound_44
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply oneStrictBound_44
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply oneStrictBound_44
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem addLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have hw2Impl : w (2 : F) ≠ 0 := by simpa using memComplSingletonIff
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have hValuationIdentity_30 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have epsilonMulVecMulVec : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have hByIdentity_250 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hByIdentity_250 epsilonMulVecMulVec) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl hValuationIdentity_30
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr hw2Impl)).mpr hsum) h2

theorem mulLtOne_28 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (memComplSingletonIff : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have hU2Impl : w (ζ ^ 2 - 1) ≤ 1 := (powLtOne_6 w hU 2).le
  have hRHSImpl : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl hU2Impl).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := addLtOne_8 w δ hap h2 memComplSingletonIff
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR hRHSImpl) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (powLtOne_6 w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem addLtE {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 arithmeticInProof_15 T R : F) (he : M = c1 * m + c2 * arithmeticInProof_15 + R) (hc1 : w (c1 - 1) < 1)
    (hc2Impl : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w arithmeticInProof_15 ≤ E)
    (hbalanced : w (arithmeticInProof_15 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * arithmeticInProof_15 - arithmeticInProof_15) + (arithmeticInProof_15 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) hbalanced) hR
  · exact mulLtE_4 w hc1 hm hE
  · exact mulLtE_4 w hc2Impl hD hE

theorem addIdentity_677 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat b) k = scaledDifferentialMinor D δ b (k + 2) := by
  simp only [scaledDifferentialMinor]
  congr 1
  fin_cases k <;> simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem powIdentity_822 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 0 = -ζ ^ 2 * scaledDifferentialMinor D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * coordinateWronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 1) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem addIdentity_1141 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 1 = -ζ * scaledDifferentialMinor D δ a 3 + (4 * δ ζ) * (a 1 * coordinateWronskian D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 2) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem powIdentity_655 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 2 = -ζ ^ 2 * scaledDifferentialMinor D δ a 2 + (4 * ζ * δ ζ) * (a 0 * coordinateWronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 1 0) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem addIdentity_658 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) 3 = -ζ * scaledDifferentialMinor D δ a 1 + (-4 * δ ζ) * (a 3 * coordinateWronskian D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 0) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, evalEqZero_3, coordinateWronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem algebraMapLtPow (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :
    ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
  have hζ1 : S.finsuppStrictBound (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have ha1Impl := hs.ne 1
  have ha2Impl := hs.ne 2
  have ha3Impl := hs.ne 3
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using ha0
  have hNLeP : 0 < maxCoordinateValuation S.finsuppStrictBound a := zero_lt_iff.mpr hN
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 with hBallIdentity_2
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have hMaxEqBy : 0 < E := zero_lt_iff.mpr hE
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have h := ht.2.1
    unfold xi2 at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ E := by
    intro k
    have h1 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a k ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    rw [scaledMinorValuationRatio, div_le_iff₀ (pow_pos hNLeP 3)] at h1
    exact h1
  have hM0Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k - scaledDifferentialMinor D S.δ0 a 0) < E := by
    intro k
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using hM (0, false) (by decide) k
  have hAlgebraMapEqHz : S.finsuppStrictBound (algebraMap K F z - 1) < 1 := subLtOne_14 S.finsuppStrictBound h2 hz' hζ1
  have hAlgebraMapIdentity_275 : S.finsuppStrictBound (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    mulLtOne_28 arithmeticAllDegreesForm (K := K) S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity memComplSingletonIff _ hz' hζ1 hAlgebraMapEqHz
  have hr : ∀ i, S.finsuppStrictBound (a i / a 0 - 1) < 1 := fun i =>
    subLtOne_27 S.finsuppStrictBound ha0 (by rw [hSqrtEqMulNonneg_3 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 → maxCoordinateValuation S.finsuppStrictBound a * x ≤ E := by
    intro x hx
    calc maxCoordinateValuation S.finsuppStrictBound a * x ≤ maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [hBallIdentity_2, mul_left_comm, ← pow_succ']
  have hDle : ∀ i j l, S.finsuppStrictBound (a i * coordinateWronskian D a j l) ≤ E := by
    intro i j l
    rw [map_mul, hSqrtEqMulNonneg_3]
    exact hNN _ (hplImpl j l)
  set T := a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)) with hT
  have hTleImpl : S.finsuppStrictBound T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [hSqrtEqMulNonneg_3]
    have h1 : S.finsuppStrictBound (coordinateWronskian D a 1 3) / (maxCoordinateValuation S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact hplImpl 1 3
    rw [hBallIdentity_2, mul_comm (maxWronskianRatio D S.finsuppStrictBound a)]
    exact mul_le_mul' le_rfl h1
  have hMulEqBy_86 : ∀ i, S.finsuppStrictBound (a i * coordinateWronskian D a 1 3 - T) < E := by
    intro i
    have e : a i * coordinateWronskian D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact mulLtE_4 S.finsuppStrictBound
      (mulLtOne_7 S.finsuppStrictBound (hr i) (mulLtOne_7 S.finsuppStrictBound (hr 1) (hr 3)))
      hTleImpl hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * coordinateWronskian D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * coordinateWronskian D a 2 3) := by
    simp only [coordinateWronskian]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have h8Impl : ∀ i, S.finsuppStrictBound (a i ^ 8 - a 0 ^ 8) < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact mulLtE_4 S.finsuppStrictBound (powLtOne_6 S.finsuppStrictBound (hr i) 8)
      (le_of_eq (by rw [map_pow, hSqrtEqMulNonneg_3])) (pow_ne_zero 8 hN)
  have hsizeInProof_2 : S.finsuppStrictBound (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3) <
      maxCoordinateValuation S.finsuppStrictBound a ^ 8 * E := by
    rw [hW]
    refine S.finsuppStrictBound.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mulStrictBound_12 (h8Impl 1) (hDle 2 1 3) hMaxEqBy
    · rw [map_mul, Valuation.map_sub_swap]
      exact mulStrictBound_12 (h8Impl 2) (hDle 1 2 3) hMaxEqBy
  have hMulEqBy_205 : ∀ i, S.finsuppStrictBound (a i * coordinateWronskian D a 0 2 - T) < E := by
    intro i
    have e : a i * coordinateWronskian D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.finsuppStrictBound.map_add_lt ?_ (mulLtE_4 S.finsuppStrictBound
      (mulLtOne_7 S.finsuppStrictBound (hr i) (hr 2)) hTleImpl hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [hSqrtEqMulNonneg_3]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc maxCoordinateValuation S.finsuppStrictBound a * S.finsuppStrictBound (a 0 ^ 7 * a 1 * a 3 * coordinateWronskian D a 0 2 - a 0 ^ 8 * a 2 * coordinateWronskian D a 1 3)
        < maxCoordinateValuation S.finsuppStrictBound a * (maxCoordinateValuation S.finsuppStrictBound a ^ 8 * E) := mul_lt_mul_of_pos_left hsizeInProof_2 hNLeP
      _ = E * (maxCoordinateValuation S.finsuppStrictBound a ^ 7 * maxCoordinateValuation S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have depGt_2 : ∀ i j l, S.finsuppStrictBound ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * coordinateWronskian D a j l) ≤ S.finsuppStrictBound 2 * E := by
    intro i j l
    have h := S.subgroupEquivIdentity.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, hSqrtEqMulNonneg_3] at h
    rw [map_mul, hBallIdentity_2]
    calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := mul_le_mul' h (hplImpl j l)
      _ = S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hLeTransIdentity_84 : S.finsuppStrictBound (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have matroidInProof_2 : ∀ x : F, S.finsuppStrictBound x ≤ S.finsuppStrictBound 2 * E →
      S.finsuppStrictBound (4 * x) < E ∧ S.finsuppStrictBound (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.finsuppStrictBound x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 hMaxEqBy)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' hLeTransIdentity_84 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' hLeTransIdentity_84 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.finsuppStrictBound (-algebraMap K F z - 1) < 1 := subLtOne_21 S.finsuppStrictBound h2 hAlgebraMapEqHz
  have hc2Impl : S.finsuppStrictBound (-algebraMap K F z ^ 2 - 1) < 1 :=
    subLtOne_21 S.finsuppStrictBound h2 (powLtOne_6 S.finsuppStrictBound hAlgebraMapEqHz 2)
  have hkeyImpl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (evalEqZero_3 (algebraMap K F z) 2 a) k -
      (scaledDifferentialMinor D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (powIdentity_822 D S.δ0 a _ hDz) hc2Impl ?_ (hmi 0) (hM0Impl 0) (hDle 2 1 3)
        (hMulEqBy_86 2) (matroidInProof_2 _ (S.finsuppStrictBound.map_add_le (depGt_2 1 3 2) (depGt_2 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact subLtOne_21 S.finsuppStrictBound h2 (mulLtOne_7 S.finsuppStrictBound hAlgebraMapEqHz hAlgebraMapIdentity_275)
    · exact addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (addIdentity_1141 D S.δ0 a _ hDz) hc1 hAlgebraMapIdentity_275 (hmi 3) (hM0Impl 3) (hDle 1 0 2)
        (hMulEqBy_205 1) (matroidInProof_2 _ (depGt_2 1 0 2)).1
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (powIdentity_655 D S.δ0 a _ hDz) hc2Impl ?_ (hmi 2) (hM0Impl 2) (hDle 0 1 3)
        (hMulEqBy_86 0) (matroidInProof_2 _ (S.finsuppStrictBound.map_add_le (depGt_2 1 0 3) (depGt_2 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact mulLtOne_7 S.finsuppStrictBound hAlgebraMapEqHz hAlgebraMapIdentity_275
    · refine addLtE S.finsuppStrictBound hE _ _ _ _ _ _ _ _
        (addIdentity_658 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (hM0Impl 1) (hDle 3 0 2)
        (hMulEqBy_205 3) (matroidInProof_2 _ (depGt_2 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact subLtOne_21 S.finsuppStrictBound h2 hAlgebraMapIdentity_275
  intro s k
  cases s
  · have hc : subMemSubmodule a (algebraMap K F z) (2, false) = evalEqZero_3 (algebraMap K F z) 2 a := by
      simp [subMemSubmodule, resultantIffRoots]
    rw [hc]
    exact hkeyImpl k
  · have hc : subMemSubmodule a (algebraMap K F z) (2, true) = existsFrameFlat (evalEqZero_3 (algebraMap K F z) 2 a) := by
      simp [subMemSubmodule, resultantIffRoots]
    rw [hc, addIdentity_677]
    exact hkeyImpl (k + 2)

theorem mulLtY {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem powLtOne_26 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem mulLtOne_21 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem addIdentity_1078 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem powStrictBound_99 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hNeInProof : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (hvImpl : ∀ i, w (b i) = maxCoordinateValuation w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : maxWronskianRatio D w b ≠ 0) :
    w (equivPermLam_2 D δ b + coordinateWronskian D b 1 3 / (b 1 * b 3) * (scaledDifferentialMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < maxWronskianRatio D w b ^ 2 := by
  have h1 := hNeInProof 1
  have h2' := hNeInProof 2
  have h3 := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination heq
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), hPowEqLtOfLeOfNe]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← hPowEqLtOfLeOfNe]; unfold eighthPowerDifference; exact sub_ne_zero.mpr hbe
  have hPowDistinct_20 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, hPowEqLtOfLeOfNe]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : equivPermLam_2 D δ b + coordinateWronskian D b 1 3 / (b 1 * b 3) * (scaledDifferentialMinor D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        coordinateWronskian D b 1 3 / (b 1 * b 3) * (coordinateWronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [addIdentity_1078]
    unfold equivPermLam_2 symbol lam
    rw [hg, hPowEqLtOfLeOfNe]
    simp only [coordinateWronskian, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = dBImpl
    generalize δ (b 1 / b 3) = detIsHomogeneous
    field_simp
    ring
  rw [key]
  have ht0Impl : maxCoordinateValuation w b ≠ 0 := by rw [← hvImpl 0]; simpa using hNeInProof 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, hvImpl, hvImpl, div_self ht0Impl]
  have hOneBound_30 : w (b 2 / b 3) = 1 := by rw [map_div₀, hvImpl, hvImpl, div_self ht0Impl]
  have hplImpl : ∀ i j : Fin 4, w (coordinateWronskian D b i j / (b i * b j)) ≤ maxWronskianRatio D w b := by
    intro i j
    rw [map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := hplImpl 1 3
  have hC := hplImpl 2 3
  have w2Impl : w (2 : F) < 1 := h2
  have submoduleInProof_20 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mulLtOne_21 w2Impl (le_of_lt w2Impl)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, hvImpl i, hvImpl 3, div_self ht0Impl, one_mul] at hm
    rw [map_div₀, hvImpl i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (maxCoordinateValuation w b)⁻¹
        ≤ w 2 * maxCoordinateValuation w b * (maxCoordinateValuation w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ ht0Impl _
  have hPowEqPowPos_14 : maxWronskianRatio D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((coordinateWronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ maxWronskianRatio D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (coordinateWronskian D b 1 3 / (b 1 * b 3) * (coordinateWronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ maxWronskianRatio D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, hOneBound_30, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt submoduleInProof_20 ?_))
    · rw [map_mul]
      refine mulLtOne_21 w2Impl (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, hOneBound_30, one_pow, map_one, max_self]
    · exact powLtOne_26 w _ hOneBound_30 hB 8
  have hPowBound_80 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, hOneBound_30, one_pow, mul_one]
    exact mulLtOne_21 submoduleInProof_20 (le_trans (he 2) (le_of_lt w2Impl))
  have hMapSubLeIdentity : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact mulLtOne_21 submoduleInProof_20 (le_trans (he 1) (le_of_lt w2Impl))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact mulLtY hP1 hR1 hPowEqPowPos_14
  · rw [map_mul]
    exact mulLtY hP1 (powLtOne_26 w _ hOneBound_30 hB 4) hPowEqPowPos_14
  · rw [map_mul]; exact mulLtY hP1 hPowBound_80 hPowEqPowPos_14
  · rw [map_mul]; exact mulLtY hP2 hMapSubLeIdentity hPowEqPowPos_14

theorem powBoundInProof_1085 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation v b ≠ 0)
    (i j : Fin 4) : v (coordinateWronskian D b i j) ≤ maxWronskianRatio D v b * maxCoordinateValuation v b ^ 2 := by
  rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem subEqSuccAbove_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D b (δ ∘ b) k - deletedCoordinateMinor D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          coordinateWronskian D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          coordinateWronskian D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          coordinateWronskian D b (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  ring

theorem powIdentity_1141 {F : Type} [Field F] (B l b1Impl b3Impl x1 x2Impl y1Impl y2 φ instLogDetMax memPowIdealOfVarsIff : F)
    (hB : B ≠ 0) (h1 : b1Impl ≠ 0) (h3 : b3Impl ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * memPowIdealOfVarsIff - y1Impl * instLogDetMax) / (B / b3Impl ^ 8 * (b1Impl / b3Impl))) / (2 * b1Impl ^ 4 * b3Impl ^ 4) -
      B * l * ((x2Impl * memPowIdealOfVarsIff - y2 * instLogDetMax) / (B / b3Impl ^ 8 * (b1Impl / b3Impl))) / (2 * b1Impl ^ 4 * b3Impl ^ 4) =
      l * ((x1 - x2Impl - φ * instLogDetMax) * memPowIdealOfVarsIff - (y1Impl - y2 - φ * memPowIdealOfVarsIff) * instLogDetMax) * b3Impl ^ 5 / (2 * b1Impl ^ 5) := by
  field_simp
  ring

theorem powIdentity_792 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = coordinateWronskian D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, coordinateWronskian]
  field_simp

theorem equivPermEqPow {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (eighthPowerDifference b / b 3 ^ 8) = 8 * (b 0 ^ 7 * coordinateWronskian D b 3 0 - b 1 ^ 7 * coordinateWronskian D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [eighthPowerDifference, Derivation.leibniz_pow, coordinateWronskian]
  field_simp
  ring

theorem mulStrictBound_44 {F : Type} [Field F] (v : Valuation F Γ) (hDLeG logInProof_5 instLogDetMax memPowIdealOfVarsIff : F)
    (t e subDep_3 subgroupNormSq : Γ) (ht : 0 < t) (he : 0 < e) (hG : v hDLeG ≤ t * subgroupNormSq) (hH : v logInProof_5 ≤ t)
    (isIntegralInProof_187 : v memPowIdealOfVarsIff ≤ e) (hDLeCard : v instLogDetMax ≤ subDep_3 * e) (hDerivativeIdentity_2 : subgroupNormSq < 1) (hSubDepLtOne : subDep_3 < 1) :
    v (hDLeG * memPowIdealOfVarsIff - logInProof_5 * instLogDetMax) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v hDLeG * v memPowIdealOfVarsIff ≤ t * subgroupNormSq * e := mul_le_mul' hG isIntegralInProof_187
      _ = subgroupNormSq * (t * e) := by rw [mul_comm t subgroupNormSq, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte hDerivativeIdentity_2
  · calc v logInProof_5 * v instLogDetMax ≤ t * (subDep_3 * e) := mul_le_mul' hH hDLeCard
      _ = subDep_3 * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte hSubDepLtOne

theorem powStrictBound_122 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hNeInProof : ∀ i, b i ≠ 0)
    (hvImpl : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound b) (hep : maxWronskianRatio D S.finsuppStrictBound b ≠ 0) (hnb : eighthPowerGapRatio S.finsuppStrictBound b < 1) :
    (∀ k, S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k) < maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) ∧
    S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < maxWronskianRatio D S.finsuppStrictBound b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hn : maxCoordinateValuation S.finsuppStrictBound b ≠ 0 := by rw [← hvImpl 0]; simpa using hNeInProof 0
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound b := zero_lt_iff.mpr hn
  have hZeroLtIffIdentity_13 : 0 < maxWronskianRatio D S.finsuppStrictBound b := zero_lt_iff.mpr hep
  have hplImpl := powBoundInProof_1085 D S.finsuppStrictBound b hn
  constructor
  · intro k
    have e : scaledDifferentialMinor D (S.δ d) b k - scaledDifferentialMinor D S.δ0 b k =
        4 * (deletedCoordinateMinor D b (S.δ d ∘ b) k - deletedCoordinateMinor D b (S.δ0 ∘ b) k) := by
      simp only [scaledDifferentialMinor]; ring
    rw [e, subEqSuccAbove_2 D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.finsuppStrictBound ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * coordinateWronskian D b j l) ≤
        S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound b * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← hvImpl i]; exact hE _) (hplImpl j l)
    have h4 : S.finsuppStrictBound (4 : F) = S.finsuppStrictBound 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.finsuppStrictBound 2 ^ 2 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound b * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2)) =
        S.finsuppStrictBound 2 ^ 3 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos hZeroLtIffIdentity_13 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases memComplSingletonIff : (2 : F) = 0
    · have z : equivPermLam_2 D (S.δ d) b = 0 ∧ equivPermLam_2 D S.δ0 b = 0 := by simp [equivPermLam_2, memComplSingletonIff]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hZeroLtIffIdentity_13 2
    by_cases hb0Impl : eighthPowerDifference b = 0
    · have z : equivPermLam_2 D (S.δ d) b = 0 ∧ equivPermLam_2 D S.δ0 b = 0 := by simp [equivPermLam_2, hb0Impl]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos hZeroLtIffIdentity_13 2
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    have key : equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b = _ :=
      powIdentity_1141 (eighthPowerDifference b) (lam D b) (b 1) (b 3) (S.δ d (eighthPowerDifference b / b 3 ^ 8))
        (S.δ0 (eighthPowerDifference b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (eighthPowerDifference b / b 3 ^ 8)) (D (b 1 / b 3)) hb0Impl h1 h3 memComplSingletonIff
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hvImpl 1, hvImpl 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have hLtOfLeOfNeIdentity_5 : 0 < S.finsuppStrictBound (2 : F) := zero_lt_iff.mpr (by simpa using memComplSingletonIff)
    rw [div_lt_iff₀ hLtOfLeOfNeIdentity_5]
    have hlam : S.finsuppStrictBound (lam D b) ≤ maxWronskianRatio D S.finsuppStrictBound b := by
      rw [lam, map_div₀, map_mul, hvImpl 1, hvImpl 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact hplImpl 3 1
    have hH : S.finsuppStrictBound (b 1 / b 3) = 1 := by
      rw [map_div₀, hvImpl 1, hvImpl 3, div_self hn]
    have hG : S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8) = eighthPowerGapRatio S.finsuppStrictBound b := by
      rw [map_div₀, map_pow, hvImpl 3, eighthPowerGapRatio]
    have isIntegralInProof_187 : S.finsuppStrictBound (D (b 1 / b 3)) ≤ maxWronskianRatio D S.finsuppStrictBound b := by
      rw [powIdentity_792 D b h3, map_div₀, map_pow, hvImpl 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact hplImpl 3 1
    have h8Impl : S.finsuppStrictBound (8 : F) = S.finsuppStrictBound 2 ^ 3 := by rw [← map_pow]; norm_num
    have hDLeCard : S.finsuppStrictBound (D (eighthPowerDifference b / b 3 ^ 8)) ≤ S.finsuppStrictBound 2 ^ 3 * maxWronskianRatio D S.finsuppStrictBound b := by
      rw [equivPermEqPow D b h3, map_div₀, map_mul, h8Impl, map_pow, hvImpl 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.finsuppStrictBound (b i ^ 7 * coordinateWronskian D b 3 j) ≤ maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, hvImpl i]
        calc maxCoordinateValuation S.finsuppStrictBound b ^ 7 * S.finsuppStrictBound (coordinateWronskian D b 3 j) ≤ maxCoordinateValuation S.finsuppStrictBound b ^ 7 * (maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 2) :=
              mul_le_mul' le_rfl (hplImpl 3 j)
          _ = maxWronskianRatio D S.finsuppStrictBound b * maxCoordinateValuation S.finsuppStrictBound b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := mulStrictBound_44 S.finsuppStrictBound
      (S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (eighthPowerDifference b / b 3 ^ 8)) (D (b 1 / b 3)) (S.finsuppStrictBound 2) (maxWronskianRatio D S.finsuppStrictBound b) (S.finsuppStrictBound 2 ^ 3)
      (eighthPowerGapRatio S.finsuppStrictBound b) hLtOfLeOfNeIdentity_5 hZeroLtIffIdentity_13 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      isIntegralInProof_187 hDLeCard hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.finsuppStrictBound (lam D b) * S.finsuppStrictBound _ ≤ maxWronskianRatio D S.finsuppStrictBound b * S.finsuppStrictBound _ := mul_le_mul' hlam le_rfl
      _ < maxWronskianRatio D S.finsuppStrictBound b * (S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound b) := mul_lt_mul_of_pos_left hY hZeroLtIffIdentity_13
      _ = maxWronskianRatio D S.finsuppStrictBound b ^ 2 * S.finsuppStrictBound 2 := by rw [sq]; ac_rfl

theorem yStrictBound_3 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem xLtY_16 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem tIdentityHA {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (hvImpl : ∀ i, w (b i) = n) (hbe : w (eighthPowerDifference b) < n ^ 8)
    (h01Impl : w (coordinateWronskian D b 0 1) < e * n ^ 2) (h23 : w (coordinateWronskian D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (scaledDifferentialMinor D δ b k) < e * n ^ 3) (hep : maxWronskianRatio D w b = e) : ToMultisetCondition D w δ b := by
  have hA : maxCoordinateValuation w b = n := tIdentity_26 w b n hvImpl
  have hA' : maxCoordinateValuation w (existsFrameFlat b) = n :=
    tIdentity_26 w _ n (fun i => by fin_cases i <;> simp [existsFrameFlat, hvImpl])
  have hem : firstPairValuationRatio w b = 1 := by
    unfold firstPairValuationRatio; rw [hvImpl, hvImpl, hA, max_self, div_self hn]
  have symbolInProof_4 : firstPairValuationRatio w (existsFrameFlat b) = 1 := by
    unfold firstPairValuationRatio; rw [hA']; simp [existsFrameFlat, hvImpl, div_self hn]
  unfold ToMultisetCondition
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨symbolInProof_4, ?_, ?_, ?_⟩
  · unfold eighthPowerGapRatio; rw [hA]
    exact yStrictBound_3 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold pairedWronskianRatio; rw [hA, hep]
    exact yStrictBound_3 (pow_ne_zero _ hn) (max_lt h01Impl h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (scaledMinorValuationRatio D w δ b)
    rw [hep]; unfold maxScaledMinorRatio; rw [hk]; unfold scaledMinorValuationRatio; rw [hA]
    exact yStrictBound_3 (pow_ne_zero _ hn) (hm k)


theorem mulIdentity_1517 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :
    S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a := by
  have hNeInProof := hs.ne
  have hvImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := maxCoordinateValuation S.finsuppStrictBound a with denInProof_13
  set e := maxWronskianRatio D S.finsuppStrictBound a with measurableEquivPiFinSuccAbove
  set ζ := algebraMap K F z with algebraMapInProof_208
  have hn : n ≠ 0 := by rw [← hvImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.finsuppStrictBound ζ = 1 := algebraMapEqOne_31 _ z hz
  have aevalMvPolynomial_21 : D ζ = 0 := D.map_algebraMap z
  have hZBound_5 : ζ ^ 8 = -1 := by rw [algebraMapInProof_208, ← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have h8Impl : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with computableGt_294
  have hplImpl : ∀ i j, coordinateWronskian D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [computableGt_294, coordinateWronskian]; field_simp [hNeInProof i, hNeInProof j]
  have hX : ∀ i j, coordinateWronskian D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [hplImpl, mul_div_cancel_right₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))]
  have hPowIdentity_499 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) = S.finsuppStrictBound (l j - l i) * n ^ 2 := by
    intro i j; rw [hplImpl, map_mul, map_mul, hvImpl, hvImpl, ← pow_two]
  have hle : ∀ i j, S.finsuppStrictBound (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.finsuppStrictBound (coordinateWronskian D a i j) / n ^ 2 ≤ e := by
      rw [measurableEquivPiFinSuccAbove, maxWronskianRatio]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [hPowIdentity_499, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.finsuppStrictBound (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, hvImpl]
  have hdiff : ∀ i j, S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.finsuppStrictBound (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, hvImpl, hvImpl, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.finsuppStrictBound (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.finsuppStrictBound (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.finsuppStrictBound 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [computableGt_294]; field_simp [hNeInProof i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have R1Impl : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have R2Impl : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have SubmoduleEvalCondition : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.finsuppStrictBound (a 0 ^ 8 * x) < n ^ 8 * e → S.finsuppStrictBound x < e := by
    intro x h; rw [map_mul, hu] at h; exact xLtY_16 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.finsuppStrictBound (x / a 0 ^ 3) < e → S.finsuppStrictBound x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [hNeInProof 0], map_mul, map_pow, hvImpl]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have hPowStrictBound_4 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k) < e * n ^ 3 := by
    intro hNl q hq k
    rw [show scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k =
      (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ q) k - scaledDifferentialMinor D S.δ0 a 0) + scaledDifferentialMinor D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ hNl)
  have hMulLtPow : S.finsuppStrictBound ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : subMemSubmodule a ζ (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hc1 : subMemSubmodule a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hc2Impl : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := hPowStrictBound_4 (hMulLtPow (by
      rw [map_mul, pow_two]
      calc _ ≤ S.finsuppStrictBound (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA hLtOfLeOfLtIdentity_9))
    have hSubEqBy_12 : S.finsuppStrictBound (l 2 - l 0) < e := by
      apply hcan; rw [R2Impl]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) hLtOfLeOfLtIdentity_9
    refine ho.1 ⟨(1, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [hvImpl]
    · rw [hc1]; simpa [eighthPowerDifference] using hdiff 0 2
    · rw [hc1, show coordinateWronskian D ![a 0, a 2, a 1, a 3] 0 1 = coordinateWronskian D a 0 2 by simp [coordinateWronskian], hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hSubEqBy_12 (hnp 2)
    · rw [hc1, show coordinateWronskian D ![a 0, a 2, a 1, a 3] 2 3 = coordinateWronskian D a 1 3 by simp [coordinateWronskian], hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := hPowStrictBound_4 (hMulLtPow (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.finsuppStrictBound (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC hLtOfLeOfLtIdentity_9))
    have hSubEqBy_11 : S.finsuppStrictBound (l 1 - l 0) < e := by
      apply hcan; rw [R1Impl]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) hLtOfLeOfLtIdentity_9
    refine ho.1 ⟨(0, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (0, false)).2⟩
    · rw [hc0]; exact hvImpl
    · rw [hc0]; simpa [eighthPowerDifference] using hdiff 0 1
    · rw [hc0, hPowIdentity_499]; exact mul_lt_mul_of_pos_right hSubEqBy_11 (hnp 2)
    · rw [hc0, hPowIdentity_499]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have hLtOfLeOfLtIdentity_9 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.finsuppStrictBound (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have hSubEqBy_13 : S.finsuppStrictBound (l 3 - l 0) < e := by
      apply hcan; rw [SubmoduleEvalCondition]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.finsuppStrictBound (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) hLtOfLeOfLtIdentity_9
    set N := scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 with denInProof_14
    set A := l 3 - l 1 with toFinsetInProof_2
    set C := l 3 - l 2 with hvalidInProof
    have hprodImpl : S.finsuppStrictBound ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [toFinsetInProof_2, hvalidInProof]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.finsuppStrictBound (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC hLtOfLeOfLtIdentity_9
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.finsuppStrictBound 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos hLtOfLeOfLtIdentity_9 hLtOfLeOfLtIdentity_9)
          _ = e * e := one_mul _
    have hNoetherian : S.finsuppStrictBound (N + A) < e := by
      refine lt_of_not_ge fun hgeImpl => ?_
      have hExpIdentity_9 : S.finsuppStrictBound (N - A - (N + A)) < S.finsuppStrictBound (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.finsuppStrictBound 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 hLtOfLeOfLtIdentity_9
          _ = e := one_mul _
          _ ≤ _ := hgeImpl
      rw [map_mul, Valuation.map_eq_of_sub_lt _ hExpIdentity_9, ← pow_two] at hprodImpl
      exact absurd hprodImpl (not_lt.mpr (pow_le_pow_left' hgeImpl 2))
    have hm0 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [denInProof_14]; field_simp [hNeInProof 0]]
      exact hNoetherian
    refine ho.1 ⟨(2, false), tIdentityHA D S.finsuppStrictBound S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (algebraMapIdentity_591 D S.finsuppStrictBound a z hzu (2, false)).2⟩
    · rw [hc2Impl]; intro i; fin_cases i <;> simp [hvImpl, hzu]
    · rw [hc2Impl]; simpa [eighthPowerDifference, mul_pow, hZBound_5] using hsum 0 3
    · rw [hc2Impl, show coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * coordinateWronskian D a 0 3 by
        simp [coordinateWronskian, aevalMvPolynomial_21]; ring, map_mul, hzu, one_mul, hPowIdentity_499]
      exact mul_lt_mul_of_pos_right hSubEqBy_13 (hnp 2)
    · rw [hc2Impl, show coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * coordinateWronskian D a 2 1 by
        simp [coordinateWronskian, aevalMvPolynomial_21]; ring, map_mul, hzu, one_mul, hPowIdentity_499]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (2, false)) k = (scaledDifferentialMinor D S.δ0 (subMemSubmodule a ζ (2, false)) k -
        (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) + (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem powIdentity_976 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) :
    a 0 ^ 8 * (coordinateWronskian D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (coordinateWronskian D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (coordinateWronskian D a 2 3 / (a 2 * a 3)) := by
  have h8Impl : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold coordinateWronskian
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem maxIdentity_284 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d
  have inlInr : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have hNDistinct : 0 < maxCoordinateValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 inlInr)
  have hL : ∀ i, S.w d (coordinateWronskian D a i 3 / (a i * a 3)) ≤
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (coordinateWronskian D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (powIdentity_976 D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ hNDistinct
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : coordinateWronskian D a 3 3 = 0 := by unfold coordinateWronskian; ring
      simp [this]
  have hplImpl : ∀ i j, S.w d (coordinateWronskian D a i j) =
      S.w d (coordinateWronskian D a i 3 / (a i * a 3) - coordinateWronskian D a j 3 / (a j * a 3)) * maxCoordinateValuation (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : coordinateWronskian D a i j = (coordinateWronskian D a i 3 / (a i * a 3) - coordinateWronskian D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold coordinateWronskian
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have famCondition_2 : coordinateWronskian D a 3 3 / (a 3 * a 3) = 0 := by unfold coordinateWronskian; simp
  unfold maxWronskianRatio
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) =
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) *
        maxCoordinateValuation (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [hplImpl]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [hplImpl, famCondition_2, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [hplImpl, famCondition_2, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 inlInr)]

theorem oneStrictBound_107 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (hvImpl : ∀ i, v (a i) = maxCoordinateValuation v a) (h01Impl : v (a 0 - a 1) < maxCoordinateValuation v a) : eighthPowerGapRatio v a < 1 := by
  have hpos : 0 < maxCoordinateValuation v a := lt_of_le_of_lt zero_le h01Impl
  have e : eighthPowerDifference a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold eighthPowerDifference; ring
  have h1 : v (a 0 + a 1) ≤ maxCoordinateValuation v a := v.map_add_le (le_of_eq (hvImpl 0)) (le_of_eq (hvImpl 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ maxCoordinateValuation v a ^ 2 :=
    v.map_add_le (by rw [map_pow, hvImpl]) (by rw [map_pow, hvImpl])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation v a ^ 4 :=
    v.map_add_le (by rw [map_pow, hvImpl]) (by rw [map_pow, hvImpl])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ maxCoordinateValuation v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ maxCoordinateValuation v a * maxCoordinateValuation v a ^ 2 * maxCoordinateValuation v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = maxCoordinateValuation v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (eighthPowerDifference a) < maxCoordinateValuation v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * maxCoordinateValuation v a ^ 7 := mul_le_mul' le_rfl hr
      _ < maxCoordinateValuation v a * maxCoordinateValuation v a ^ 7 := mul_lt_mul_of_pos_right h01Impl (pow_pos hpos 7)
      _ = maxCoordinateValuation v a ^ 8 := (pow_succ' _ 7).symm
  unfold eighthPowerGapRatio
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem mulBoundInProof_312 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (hvImpl : ∀ i, v (a i) = maxCoordinateValuation v a)
    (i j : Fin 4) : v (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D v a := by
  rw [map_div₀, map_mul, hvImpl, hvImpl, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem powBoundInProof_1853 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d hR
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := existsMemEqSupUnivEq_6 S a hO d
  have hle : maxWronskianRatio D (S.w d) a ≤ maxWronskianRatio D S.finsuppStrictBound a ∧ maxScaledMinorRatio D (S.w d) (S.δ d) a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have h1 := ht.1.2.2.2 d
    unfold xi2 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  have hg0 : S.finsuppStrictBound (coordinateWronskian D a q.1 q.2 / (a q.1 * a q.2)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_div₀, map_mul, hSqrtEqMulNonneg_3, hSqrtEqMulNonneg_3, ← pow_two, maxWronskianRatio]
    exact congrArg (· / maxCoordinateValuation S.finsuppStrictBound a ^ 2) hq.symm
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < maxCoordinateValuation S.finsuppStrictBound a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := oneStrictBound_107 S.finsuppStrictBound a hSqrtEqMulNonneg_3 (hO 0 1)
  have hF := (powStrictBound_122 S d a hs.ne hSqrtEqMulNonneg_3 hY hnb).1 0
  have hE0 : S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) < maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_div₀, map_pow, hSqrtEqMulNonneg_3]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    by_cases hz : (scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply zeroLtIffWithZeroLt hY
    rw [S.size]
    apply ltTrichotomyAbsurdLt_3 (by simpa using hz) hY
      (by rw [← hg0, S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hE0
  have hm1 : S.w d (scaledDifferentialMinor D (S.δ d) a 0 / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := scaledMinorValuationRatio D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have e : scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 = scaledDifferentialMinor D (S.δ d) a 0 / a 0 ^ 3 -
        (scaledDifferentialMinor D (S.δ d) a 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ maxWronskianRatio D S.finsuppStrictBound a →
      S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (mulBoundInProof_312 D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (mulBoundInProof_312 D (S.w d) a htop 2 3) hle.1)⟩

theorem yStrictBound_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (g h : F) (Y : Γ) (hY : S.finsuppStrictBound h = Y)
    (hgh : S.finsuppStrictBound g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.finsuppStrictBound h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply zeroLtIffWithZeroLt hh
  rw [S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hg) hh (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hgh

theorem mulBoundInProof_359 {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem algebraMapEqT_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (subMemSubmodule a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hz, ht]

theorem existsFinCasesAbsurd {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, subMemSubmodule a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · cases s <;> fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · exact absurd rfl hq

theorem mulLeNonnegative {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ∧
      (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
               (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
               coordinateWronskian D a 1 3 / (a 1 * a 3) ∨
        coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
          (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
          -(coordinateWronskian D a 1 3 / (a 1 * a 3)))) ∨
    (v (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ pairedWronskianRatio D v (subMemSubmodule a (algebraMap K F z) q) ∧
      (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
               (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
               coordinateWronskian D a 2 3 / (a 2 * a 3) ∨
        coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) 1 3 /
          (subMemSubmodule a (algebraMap K F z) q 1 * subMemSubmodule a (algebraMap K F z) q 3) =
          -(coordinateWronskian D a 2 3 / (a 2 * a 3)))) := by
  have hgeImpl := powLeNonnegative_4 D v a z t hz ht q
  have e : ∀ i j, v (coordinateWronskian D a i j / (a i * a j)) = v (coordinateWronskian D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using hgeImpl, ?_⟩
    cases s
    · left; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
    · right; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]; ring
  · right
    refine ⟨by rw [e]; simpa using hgeImpl, ?_⟩
    cases s
    · left; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
    · right; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]; ring
  · exact absurd rfl hq

theorem powIdentity_555 {F : Type} [Field F] (la m m0 a0 c1 c2 c3Impl : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : c3Impl ≠ 0) :
    la * (m / (c1 * c2 * c3Impl)) * (c2 ^ 8 / (c1 ^ 4 * c3Impl ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / c3Impl) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / c3Impl)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / c3Impl) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / c3Impl)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem powBoundInProof_1893 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) q) k - scaledDifferentialMinor D S.δ0 a 0) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d q hq hR
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := existsMemEqSupUnivEq_6 S a hO d
  have hu0 := algebraMapEqOne_31 S.finsuppStrictBound z hz
  have hud := algebraMapEqOne_31 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have memComplSingletonIff : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have hfam := mulLeNonnegative D (S.w d) a z (maxCoordinateValuation (S.w d) a) hud htd q hq
  have hNormLeX := existsFinCasesAbsurd a (algebraMap K F z) q hq
  have hc0 := algebraMapEqT_7 S.finsuppStrictBound a z (maxCoordinateValuation S.finsuppStrictBound a) hu0 hSqrtEqMulNonneg_3 q
  have hcd := algebraMapEqT_7 (S.w d) a z (maxCoordinateValuation (S.w d) a) hud htd q
  have hSymbol := (algebraMapIdentity_591 D (S.w d) a z hud q).2
  have hValueNeZero_27 := (algebraMapIdentity_591 D S.finsuppStrictBound a z hu0 q).2
  have hM0Impl := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := subMemSubmodule a ζ q with hcqImpl
  set t0 := maxCoordinateValuation S.finsuppStrictBound a with ht0Impl
  set t := maxCoordinateValuation (S.w d) a with httImpl
  set e0 := maxWronskianRatio D S.finsuppStrictBound a with he0
  set A := coordinateWronskian D a 1 3 / (a 1 * a 3) with hA
  set C := coordinateWronskian D a 2 3 / (a 2 * a 3) with hCdef
  set N := scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 with hXIdentity_2
  have hscImpl : SubMatrixRelEqCases D c := hAlgebraMapIdentity_127.1
  have hX0NeAlgebraMap : maxCoordinateValuation S.finsuppStrictBound c = t0 := tIdentity_26 _ _ _ hc0
  have hDetFinThree_4 : maxCoordinateValuation (S.w d) c = t := tIdentity_26 _ _ _ hcd
  have hMapZeroDistinct_3 : t0 ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hs.ne 0
  have hTDistinct_3 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hE0NeProdNeZeroIff : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (hAlgebraMapIdentity_127.2 hR).1]; exact hxb
  have hR' := hR
  unfold ToMultisetCondition at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : firstPairValuationRatio (S.w d) c = 1 := by
    unfold firstPairValuationRatio; rw [hcd, hcd, max_self, hDetFinThree_4]; exact div_self hTDistinct_3
  have hNonnegativeEqBy_13 : (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hMaxNonnegativeEqBy_2 : S.w d (equivPermLam_2 D (S.δ d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hNonnegativeEqSqLe : pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans hNonnegativeEqBy_13 hzb)
  have hPowEqSqLe : S.w d (equivPermLam_2 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans hMaxNonnegativeEqBy_2 hzb)
  have hValuation_5 : maxWronskianRatio D (S.w d) c = max (S.w d A) (S.w d C) := by rw [hSymbol]; exact hE d
  have hY : S.finsuppStrictBound (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := coordinateWronskian D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, hSumMemRange, hLtInProof_21⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ pairedWronskianRatio D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases hfam with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have hAevalGtElim : S.finsuppStrictBound Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have hLamNeZero : S.finsuppStrictBound la = e0 := by
    rcases hLtInProof_21 with h | h <;> rw [h]
    · exact hAevalGtElim
    · rw [Valuation.map_neg]; exact hAevalGtElim
  have hSubringIdentityNeValuation : S.w d la = S.w d Q := by
    rcases hLtInProof_21 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt hSumMemRange hnn
    rw [hValuation_5, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have hPowEqBy_708 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' hSumMemRange ?_) hNonnegativeEqSqLe
    rw [hValuation_5, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have hNdImpl := yStrictBound_2 S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hNdImpl) ?_)
    rw [hAC]; exact hPowEqBy_708
  have hdiff : ∀ j k, S.finsuppStrictBound (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := hNormLeX j
    obtain ⟨k', hk⟩ := hNormLeX k
    rw [hj, hk]; exact hO j' k'
  have hv0Impl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := fun i => by rw [hX0NeAlgebraMap, hc0]
  have hDetFinThree_40 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by rw [hValueNeZero_27]; exact hE0NeProdNeZeroIff
  have hLeTransIdentity_57 : S.finsuppStrictBound (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (hscImpl.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr hMapZeroDistinct_3)]
    exact hdiff 2 3
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c < 1 := by
    unfold eighthPowerGapRatio eighthPowerDifference
    rw [hX0NeAlgebraMap, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.finsuppStrictBound (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := powStrictBound_99 arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 memComplSingletonIff S.subgroupEquivIdentity c hscImpl.eq hscImpl.ne hscImpl.off.1 hv0Impl hLeTransIdentity_57
    hDetFinThree_40
  have hDF := (powStrictBound_122 S d c hscImpl.ne hv0Impl hDetFinThree_40 hNbNonneg).2
  rw [hValueNeZero_27] at hDE hDF
  set powerSeries := la * (scaledDifferentialMinor D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with hT0Impl
  have hg2 : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c + powerSeries) < e0 ^ 2 := by
    have e : equivPermLam_2 D (S.δ d) c + powerSeries =
        (equivPermLam_2 D (S.δ d) c - equivPermLam_2 D S.δ0 c) + (equivPermLam_2 D S.δ0 c + powerSeries) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have hPowerSeriesEqBy : S.w d powerSeries ≤ e0 ^ 2 := by
    have hMulIdentity_126 := yStrictBound_2 S _ (A * A) _ hY hg2 d
    have e : powerSeries = (equivPermLam_2 D (S.δ d) c + powerSeries) - equivPermLam_2 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hMulIdentity_126) hPowEqSqLe)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((scaledDifferentialMinor D S.δ0 c 0 - scaledDifferentialMinor D S.δ0 a 0) / a 0 ^ 3) with hBallIdentity_2
  have hSizeNonneg : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs hasImpl
    simp only [hU, map_mul, map_pow, map_div₀, hcs, hasImpl, div_self hs0, one_pow, mul_one]
  have key : powerSeries = la * U * N + E :=
    powIdentity_555 la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (hscImpl.ne 1) (hscImpl.ne 2) (hscImpl.ne 3)
  have hE0 : S.finsuppStrictBound E < e0 ^ 2 := by
    rw [hBallIdentity_2, map_mul, map_mul, hSizeNonneg S.finsuppStrictBound t0 hMapZeroDistinct_3 hc0 (hSqrtEqMulNonneg_3 0), mul_one, hLamNeZero, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr hE0NeProdNeZeroIff)
    rw [map_div₀, map_pow, hSqrtEqMulNonneg_3 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMapZeroDistinct_3))]
    exact hM0Impl
  have polynomialCondition_12 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have detFinThree_13 := yStrictBound_2 S E (A * A) _ hY hE0 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = powerSeries - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le hPowerSeriesEqBy (le_of_lt detFinThree_13))
    rwa [map_mul, map_mul, hSizeNonneg (S.w d) t hTDistinct_3 hcd (htd 0), mul_one, hSubringIdentityNeValuation, ← map_mul] at h
  have hfin := mulBoundInProof_359 (S.w d) N P Q (e0 ^ 2) hlt hPowEqBy_708 polynomialCondition_12 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4

theorem subBound_58 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have hgvImpl : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgvImpl)]
  simpa using hm

theorem symbolEqMul_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 2 / (c 2 * c 3))) := by
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have subNeZero : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have e11 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have e12Impl : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, symbol, coordinateWronskian, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, subNeZero, e11, e12Impl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem mulBoundInProof_493 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = maxCoordinateValuation w c) (i j : Fin 4) :
    w (coordinateWronskian D c i j / (c j * c i)) ≤ maxWronskianRatio D w c := by
  have hle : w (coordinateWronskian D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [maxWronskianRatio, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem symbolLePow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = maxCoordinateValuation w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0) ≤
      w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  have hA := subBound_58 w δ hap (c 2) (c 3) (hNeInProof 2) (hNeInProof 3)
  have hB := subBound_58 w δ hap (c 1) (c 3) (hNeInProof 1) (hNeInProof 3)
  have hX1 := mulBoundInProof_493 D w c hc 3 1
  have hX2 := mulBoundInProof_493 D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = maxCoordinateValuation w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have h8Impl : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [symbolEqMul_7 D δ c hNeInProof, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (coordinateWronskian D c 3 2 / (c 2 * c 3))) ≤ w 2 * maxWronskianRatio D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * maxCoordinateValuation w c ^ 3 * _ ≤ w 4 * maxCoordinateValuation w c ^ 3 * (w 2 * maxWronskianRatio D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl]; ac_rfl

theorem symbolIdentity_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h8Impl : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply h8Impl
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have hbal : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero h8Impl (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [hbal]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem lamIdentity_98 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h8Impl : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hNeInProof : ∀ i, c i ≠ 0) :
    equivPermLam_2 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hbe : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold eighthPowerDifference
    field_simp
    linear_combination heq
  have hlam : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := symbolIdentity_9 D δ h8Impl h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← hlam] at key
  rw [← key]
  unfold equivPermLam_2
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem oneBound_393 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem powBoundInProof_1113 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (oneBound_393 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem subLtOne_40 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with hxdef
  have hidImpl : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [hxdef]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := powBoundInProof_1113 w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have hDivPosIdentity_4 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have memComplSingletonIff_4 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have hMulLeQ_2 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := hDivPosIdentity_4
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [hidImpl]
    exact w.map_sub_lt (lt_of_lt_of_le hB memComplSingletonIff_4) hMulLeQ_2
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem powLeMax_22 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have hpowImpl : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set prodEqMul := w 2 with hm2Impl
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := hpowImpl 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have idealInProof_67 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right idealInProof_67 t
  have hZModNeLinearCombination : prodEqMul ≤ 1 := h2.le
  have hPowEqBy_43 : w (2 * (B ^ 2 - 1)) ≤ prodEqMul := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 prodEqMul
  have hltInProof_2 : w 4 ≤ prodEqMul := by
    rw [h4, pow_two]; simpa using mul_le_mul_right hZModNeLinearCombination prodEqMul
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t prodEqMul with hc | hc
  · have hum : w u ≤ prodEqMul :=
      hu.trans (max_le (hr.trans (max_le hPowEqBy_43 (max_le hltInProof_2 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have ht0Impl : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have subIff_4 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (prodEqMul * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ ht0Impl, mul_inv_cancel_right₀ ht0Impl] at h'
        exact absurd h' (not_le.mpr hc)
    have hn0Impl : n ≠ 0 := by
      intro h0; rw [h0] at subIff_4
      exact ht0Impl (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm subIff_4 zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans subIff_4
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (hPowEqBy_43.trans hc.le)
        (max_le (hltInProof_2.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ hn0Impl]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right subIff_4 _

theorem valueNeZero_620 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem yBound_6 {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem mapMulMulLeOfLeOneRightLe {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem lamLeMax (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hNeInProof : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = maxCoordinateValuation w c) (hb : eighthPowerGapRatio w c < 1) :
    (w (lam D c * scaledDifferentialMinor D δ c 0) / maxCoordinateValuation w c ^ 3) ^ 2 ≤ max (maxNonnegative_3 D w δ c) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have h8Impl : (8 : F) ≠ 0 := by
    exact_mod_cast valueNeZero_620 (K := K) (F := F) 8 (by norm_num)
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    exact_mod_cast valueNeZero_620 (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (hNeInProof 0)
  have honeImpl : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self inlInr]
  have hwB : w (c 2 / c 3) = 1 := honeImpl 2 3
  have hMapDivIdentity_10 : w (c 3 / c 1) = 1 := honeImpl 3 1
  have hPowIdentity_11 : w (c 1 * c 2 * c 3) = maxCoordinateValuation w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [eighthPowerDifference, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (hNeInProof 3)]
    linear_combination heq
  have hnb : eighthPowerGapRatio w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [eighthPowerGapRatio, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 inlInr),
      mul_one]
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hc, hc, max_self, div_self inlInr]
  have hL : w (lam D c) ≤ maxWronskianRatio D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, maxWronskianRatio, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have hz1Impl : w (equivPermLam_2 D δ c) ^ 2 ≤ maxNonnegative_3 D w δ c := by
    rw [maxNonnegative_3, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : weightedWronskianRatio D w c ≤ maxNonnegative_3 D w δ c := by
    rw [maxNonnegative_3]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : weightedWronskianRatio D w c =
      maxWronskianRatio D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [weightedWronskianRatio, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := subLtOne_40 w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := powLeMax_22 w h2 memComplSingletonIff (c 2 / c 3) _ (maxWronskianRatio D w c) hB1 hr
  have hC := lamIdentity_98 D δ c h8Impl h0 heq hNeInProof
  have hbasisInl := symbolLePow D w δ hap c hNeInProof hc
  have hP : w (equivPermLam_2 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, hMapDivIdentity_10, one_pow, one_mul]
  have hkeyImpl : (c 2 / c 3) ^ 8 * (lam D c * scaledDifferentialMinor D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaledDifferentialMinor D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * scaledDifferentialMinor D δ c 0)) = w (lam D c * scaledDifferentialMinor D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * scaledDifferentialMinor D δ c 0) ≤ max (maxCoordinateValuation w c ^ 3 * max (w (equivPermLam_2 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2))
      (maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3)) := by
    rw [← hx, hkeyImpl]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, hPowIdentity_11, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL hbasisInl
  have hY : w (lam D c * scaledDifferentialMinor D δ c 0) ≤ maxCoordinateValuation w c ^ 3 * max (w (equivPermLam_2 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) = maxCoordinateValuation w c ^ 3 * (w 8 * maxWronskianRatio D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (mapMulMulLeOfLeOneRightLe w h2) _
  refine le_trans (pow_le_pow_left' (yBound_6 (pow_ne_zero 3 inlInr) hY) 2) ?_
  rcases max_choice (w (equivPermLam_2 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans hz1Impl (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * maxWronskianRatio D w c ^ 2)
        (w 2 * maxWronskianRatio D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem powStrictBound_85 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.finsuppStrictBound g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have hOneIdentity_12 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr hOneIdentity_12
  have hRootNeValuation : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hsmImpl : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hgp : S.finsuppStrictBound (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply zeroLtIffWithZeroLt hOneIdentity_12
  rw [S.size]
  have e : Y ^ 2 = S.finsuppStrictBound (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply ltTrichotomyAbsurdLt_3 (by simpa using hRootNeValuation) hgp (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  rw [map_mul]
  calc S.finsuppStrictBound 2 * S.finsuppStrictBound (g ^ 2) < 1 * S.finsuppStrictBound (g ^ 2) :=
        mul_lt_mul_of_pos_right hsmImpl (zero_lt_iff.mpr hgp)
    _ = S.finsuppStrictBound (g ^ 2) := one_mul _


theorem algebraMapLePow_8 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (hAlgebraMapIdentity_127.2 hR).1
  have htop := existsMemEqSupUnivEq_6 S a hO d
  have hcvImpl : ∀ i, S.w d (subMemSubmodule a (algebraMap K F z) (2, s) i) = maxCoordinateValuation (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hζ1, htop]
  have hnc : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) = maxCoordinateValuation (S.w d) a :=
    tIdentity_26 _ _ _ hcvImpl
  have hDA := algebraMapIdentity_591 D (S.w d) a z hζ1 (2, s)
  have hb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold ToMultisetCondition at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := lamLeMax arithmeticAllDegreesForm D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) h2
    (S.ap d) hAlgebraMapIdentity_127.1.eq hAlgebraMapIdentity_127.1.ne (fun i => by rw [hcvImpl, hnc]) hb
  have hlam : S.w d (lam D (subMemSubmodule a (algebraMap K F z) (2, s)) *
      scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) =
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have hValueNonneg_2 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have ha1Impl := hs.ne 1
    have ha3Impl := hs.ne 3
    cases s
    · have e : lam D (subMemSubmodule a (algebraMap K F z) (2, false)) = coordinateWronskian D a 1 3 / (a 1 * a 3) := by
        simp only [lam, subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (subMemSubmodule a (algebraMap K F z) (2, true)) = -(coordinateWronskian D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [hlam, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact powStrictBound_85 S d _ _ hValueNeZero_27 hF.1
    · rw [hm]; exact powStrictBound_85 S d _ _ hValueNeZero_27 hF.2.1
  have e4 : (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * maxWronskianRatio D (S.w d) a ^ 2) ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← e4]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) /
      maxCoordinateValuation (S.w d) a ^ 3) ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by
    rw [e4]; exact le_trans hF' (max_le hX hsq)
  have hk2Impl := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have hn0Impl : maxCoordinateValuation (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) /
        maxCoordinateValuation (S.w d) a ^ 3 * maxCoordinateValuation (S.w d) a ^ 3 := (div_mul_cancel₀ _ hn0Impl).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hk2Impl zero_le

theorem ofLexIdentity_2 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [logLeNatAbs]

theorem mulEqAdd_98 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, ofLexIdentity_2, ofLexIdentity_2,
    ofLexIdentity_2, toAdd_mul, ofLex_add, Prod.fst_add]

theorem powEqMul_103 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, ofLexIdentity_2]
    simp
  | succ n ih =>
    rw [pow_succ, mulEqAdd_98 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem subEqMul_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    scaledDifferentialMinor D δ b 0 - scaledDifferentialMinor D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * coordinateWronskian D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * coordinateWronskian D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * coordinateWronskian D b 1 2) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian, Fin.succAbove]
  ring

theorem algebraMapLtPow_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0 -
      scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) 0)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.finsuppStrictBound (algebraMap K F z) = 1 := algebraMapEqOne_31 _ z hz
  obtain ⟨hnA, hep⟩ := algebraMapIdentity_591 D S.finsuppStrictBound a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := subMemSubmodule a (algebraMap K F z) (2, s) with hc
  set g := coordinateWronskian D a 1 3 / (a 1 * a 3) with hg
  have hcvImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hu0, hSqrtEqMulNonneg_3]
  have hnz : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hSqrtEqMulNonneg_3 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have epInProof_6 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have hplImpl : ∀ j k, S.finsuppStrictBound (coordinateWronskian D c j k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    intro j k
    have h1 : S.finsuppStrictBound (coordinateWronskian D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2)) =
        maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
      rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.finsuppStrictBound (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    have := hφ (c i)
    rw [hcvImpl i] at this
    simpa using this
  have htermImpl : ∀ i j k, S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
      S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (hplImpl j k)
  have hdiff : S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) ≤
      S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2)) := by
    rw [subEqMul_17 D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (htermImpl 1 2 3) (htermImpl 2 1 3)) (htermImpl 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.finsuppStrictBound y = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, hSqrtEqMulNonneg_3]
  have hy0 : S.finsuppStrictBound y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hnz)
  have h8Impl : S.finsuppStrictBound (8 : F) = S.finsuppStrictBound 4 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hPowEqOnePow : S.finsuppStrictBound (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hlt0 : S.finsuppStrictBound (g * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0)) < S.finsuppStrictBound y := by
    rw [map_mul, hF.1]
    calc maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0)
        ≤ maxWronskianRatio D S.finsuppStrictBound a * (S.finsuppStrictBound 4 * (S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.finsuppStrictBound (8 : F) * S.finsuppStrictBound y := by
          rw [h8Impl, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.finsuppStrictBound y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) hPowEqOnePow
  have hnd : S.w d (a 0) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d 0
  have hDetFinThree_29 : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have hR0Impl : maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hDetFinThree_29)
  by_cases hx : g * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hR0Impl
  apply zeroLtIffWithZeroLt hR0Impl
  rw [S.size]
  have hl := ltTrichotomyAbsurdLt_3 (by simpa using hx) hy0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hlt0
  have hlg : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := by rw [← hnd, ← hSqrtEqMulNonneg_3 0, S.size]
  rw [hwy, mulEqAdd_98 (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hnz),
    powEqMul_103 hnz, ← hlg, ← powEqMul_103 hDetFinThree_29,
    ← mulEqAdd_98 (pow_ne_zero _ epInProof_6) (pow_ne_zero _ hDetFinThree_29)] at hl
  exact hl

theorem algebraMapLePow_10 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hK : ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) 0 -
      scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) 0)) < maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) * (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 + coordinateWronskian D a 1 3 / (a 1 * a 3))) ≤
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  set A := coordinateWronskian D a 1 3 / (a 1 * a 3) with toFinsetInProof_2
  set c := subMemSubmodule a (algebraMap K F z) (2, s) with submoduleInProof_696
  have hY0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hSqrtEqMulNonneg_3 : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => hLtOfLtOfLeDistinct_2 (by rw [← hSqrtEqMulNonneg_3 0, h, map_zero])
  have hd0Impl : S.w d (a 0) = maxCoordinateValuation (S.w d) a := existsMemEqSupUnivEq_6 S a hO d 0
  have hMaxIdentity_15 : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hd0Impl]; simpa using ha0
  have h1 : S.w d (A * scaledDifferentialMinor D S.δ0 c 0) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have e : A * scaledDifferentialMinor D S.δ0 c 0 =
        A * scaledDifferentialMinor D (S.δ d) c 0 - A * (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
      maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have hw0 : S.finsuppStrictBound (A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [map_mul, hF.1]
      calc maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A))
          < maxWronskianRatio D S.finsuppStrictBound a * (maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr hY0Impl)
        _ = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have hValueNonneg_22 : S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a := hκ.symm.trans hF.1
    have hFinrankNeNe_3 : algebraMap K F κ ≠ 0 := fun h => hY0Impl (by rw [← hValueNonneg_22, h, map_zero])
    have lamInProof_90 : S.w d (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a := by
      rw [← hValueNonneg_22]
      exact finitePlaceMaximalIdealInjEq (by simpa using hFinrankNeNe_3) (by simpa using hFinrankNeNe_3) (S.size _ _)
        (by rw [S.const, S.hPrimrecSuccEqZero])
    have hAevalDistinct_2 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hFinrankNeNe_3) (pow_ne_zero _ ha0)
    have detFinThree_13 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, lamInProof_90, hd0Impl]
    have hE0 : S.finsuppStrictBound (algebraMap K F κ ^ 2 * a 0 ^ 3) = maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [map_mul, map_pow, map_pow, hValueNonneg_22, hSqrtEqMulNonneg_3 0]
    rw [← detFinThree_13]
    by_cases hz0Impl : A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [hz0Impl, map_zero]; exact zero_lt_iff.mpr (by simpa using hAevalDistinct_2)
    apply zeroLtIffWithZeroLt (by simpa using hAevalDistinct_2)
    rw [S.size, S.size]
    exact ltTrichotomyAbsurdLt_3 (by simpa using hz0Impl) (by simpa using hAevalDistinct_2) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      (hE0 ▸ hw0)
  have h3 : S.w d (A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation (S.w d) a ^ 3 := by
    have e : A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * scaledDifferentialMinor D S.δ0 c 0 - A * (scaledDifferentialMinor D S.δ0 c 0 - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3 + A) = A * (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, hd0Impl]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hMaxIdentity_15))).mpr h3

theorem mulEqAdd_184 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem valueEqZero_1214 : logLeNatAbs (1 : Γ) = 0 := by
  have h := mulEqAdd_184 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem algebraMapLeMax_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) →
      S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3)) *
          max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧
        S.w d 2 * max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) ^ 2 <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  have hY : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := existsMemEqSupUnivEq_6 S a hO d
  have hu := algebraMapEqOne_31 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases memComplSingletonIff : S.w d (2 : F) = 0
    · rw [memComplSingletonIff]; exact zero_lt_one
    have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
    have hRootNeValuation : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
    apply zeroLtIffWithZeroLt one_ne_zero
    rw [S.size]
    have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using hRootNeValuation)
      (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hAlgebraMapIdentity_127 := (pderivInProof_11 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [hAlgebraMapIdentity_127.1, hB] at hb
  have hz2 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s))) ^ 2 ≤
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    have h4 : (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
        maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s))) ^ 2 ≤ (maxWronskianRatio D S.finsuppStrictBound a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have hgeImpl := powLeNonnegative_4 D (S.w d) a z (maxCoordinateValuation (S.w d) a) hu ht' (2, s)
  have hNeInProof := hs.ne
  have e : coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3) = coordinateWronskian D a 1 2 / (a 1 * a 2) := by
    have h1 := hNeInProof 1
    have h2' := hNeInProof 2
    have h3 := hNeInProof 3
    simp only [coordinateWronskian]
    field_simp
    ring
  have hAC : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using hgeImpl
  have hep : maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) =
      max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) := by
    rw [(algebraMapIdentity_591 D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3))) with hMdefImpl
    have hA0Impl : coordinateWronskian D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have hM0Impl : M ≠ 0 := by
      intro h0
      have : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact hA0Impl ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have lamInProof_80 : logLeNatAbs M = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) := by
      rcases max_choice (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [hMdefImpl, h, S.size, hF.1]
      · rw [hMdefImpl, h, S.size, hF.2.1]
    by_cases memComplSingletonIff : (2 : F) = 0
    · rw [memComplSingletonIff, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have hw2Impl : S.w d (2 : F) ≠ 0 := by simpa using memComplSingletonIff
    have hl2Impl : logLeNatAbs (S.w d 2) < 0 := by
      rw [S.size, ← valueEqZero_1214]
      have h0 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
      have := ltTrichotomyAbsurdLt_3 (γ := S.finsuppStrictBound (2 : F)) (γ' := S.finsuppStrictBound 1) (by simpa using memComplSingletonIff)
        (by simp) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by simpa using h0)
      simpa using this
    apply zeroLtIffWithZeroLt (pow_ne_zero 2 hY)
    rw [sq, sq, mulEqAdd_184 hw2Impl (mul_ne_zero hM0Impl hM0Impl),
      mulEqAdd_184 hM0Impl hM0Impl, mulEqAdd_184 hY hY, lamInProof_80]
    linarith

theorem powIdentity_1152 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, maxWronskianRatio D S.finsuppStrictBound a ^ 2 = S.finsuppStrictBound g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.finsuppStrictBound (a i))
  have hk' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a k) := hk
  refine ⟨(coordinateWronskian D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : maxWronskianRatio D S.finsuppStrictBound a = S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    unfold maxWronskianRatio; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem powStrictBound_153 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2) :
    ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) <
      maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := powIdentity_1152 S a
  have hpos : 0 < maxWronskianRatio D S.finsuppStrictBound a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.finsuppStrictBound g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply zeroLtIffWithZeroLt hg0
  rw [S.size]
  exact ltTrichotomyAbsurdLt_3 (by simpa using hx) hg0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hN

theorem mulLePow_124 {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (detFinThree_29 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with hvdef
  have hle3 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases hvImpl : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) hvImpl
    have hc : w C ≤ e := le_trans (le_max_right _ _) hvImpl
    have hPowEqBy_580 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le detFinThree_29.le hPowEqBy_580)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge hvImpl
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [hvdef, h, max_self], by rw [hvdef, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have hMulEqMapMul_7 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [hMulEqMapMul_7]; exact lt_trans detFinThree_29 hE), hMulEqMapMul_7]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have hNoetherian : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le hNoetherian (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (hle3 _ _ _) (max_le (max_le hNoetherian hm) (h2' C hc).le)

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4

theorem powBoundInProof_1702 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hM2 : ∀ s k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (subMemSubmodule a (algebraMap K F z) (2, s)) k - (scaledDifferentialMinor D S.δ0 a 0 + a 0 ^ 3 * (coordinateWronskian D a 1 3 / (a 1 * a 3)))) <
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hE : ∀ d, maxWronskianRatio D (S.w d) a = max (S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3))) (S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) → S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLeMax_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.mulLePow_124 (S.w d) _ _ _ _
    (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLePow_10 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLePow_8 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE)
      (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.algebraMapLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_4.powStrictBound_153 S a hN d) h2

theorem xEqY_76 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem withZeroCoeLtCoeLt_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem neZeroIffMapZeroLt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.finsuppStrictBound h ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hh
  have g0Impl : S.finsuppStrictBound g ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mpr hg
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (withZeroCoeLtCoeLt_2 h0 g0Impl H).le)
    · exact absurd hlt (by rw [finitePlaceMaximalIdealInjEq h0 g0Impl H (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])]; exact lt_irrefl _)
  exact withZeroCoeLtCoeLt_2 ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem yIdentityNeZeroIffEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.finsuppStrictBound g) (d : S.Dir) : S.w d g = S.finsuppStrictBound g :=
  yIdentity_95 S (S.finsuppStrictBound g) (S.finsuppStrictBound.ne_zero_iff.mpr hg) (S.hPrimrecSuccEqZero g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem mulLtB {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem addEqE {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have hNLePow_3 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have hprodImpl : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hNLePow_3 zero_le' he
  have hidImpl : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have hsmImpl : v (Y * (Y + X)) < e ^ 2 := by
    rw [hidImpl]; exact Valuation.map_sub_lt _ hN hprodImpl
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at hsmImpl
    exact absurd hsmImpl (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have hid2 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [hid2]; exact Valuation.map_sub_lt _ hYX (mulLtB v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem powIdentity_707 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have he2Impl : 0 < e ^ 2 := pow_pos he0 2
  have hMulEqMapMul_9 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have hidImpl : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hMulEqMapMul_9]; exact hN), hMulEqMapMul_9]
  have hNe : v N = e := xEqY_76 (by rw [← map_pow, hN2])
  have hCNImpl : v (C + N) = e := addEqE v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine addEqE v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have hidImpl : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have hvImpl : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, hCNImpl, sq]
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hvImpl]; exact hN), hvImpl]
  have hs2Impl : v (N * (N - C)) = e ^ 2 := by
    have hidImpl : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have hvImpl : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [hidImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [hvImpl]; exact hN), hvImpl]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have hidImpl : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have hNoetherian : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [hidImpl, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact mulLtB v h2 he0 hNoetherian), hNe, hAC, sq]
  have hsmImpl : v (N ^ 2 - A * C) < e ^ 2 := by
    have hidImpl : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [hidImpl]
    exact Valuation.map_sub_lt _ hN (mulLtB v h2 he2Impl hMulEqMapMul_9.le)
  refine ⟨hNe, hs1, hs2Impl, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left hsmImpl he2Impl

theorem subIdentity_327 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (h2 : S.finsuppStrictBound 2 < 1) {N A C : F} {e : Γ}
    (hA : S.finsuppStrictBound A = e) (hC : S.finsuppStrictBound C = e) (hAC : S.finsuppStrictBound (A - C) = e)
    (hN : S.finsuppStrictBound (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, hsmImpl⟩ := powIdentity_707 S.finsuppStrictBound h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have inlInr : N ≠ 0 := S.finsuppStrictBound.ne_zero_iff.mp (by rw [hNe]; exact he)
  have hNeInProof : ∀ {g : F}, S.finsuppStrictBound g = e ^ 2 → g ≠ 0 := fun hg =>
    S.finsuppStrictBound.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact yIdentityNeZeroIffEq S (hNeInProof h1) (fun d => by rw [h1]; exact (hS d).1) d
  have hs2Impl : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact yIdentityNeZeroIffEq S (hNeInProof h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine yIdentityNeZeroIffEq S (hNeInProof ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, hs2Impl, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, hs2Impl, ← pow_add]
  have hNdImpl : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      neZeroIffMapZeroLt S (hNeInProof h1 |> fun h => mul_ne_zero h (hNeInProof h2'))
        (by rw [map_mul S.finsuppStrictBound (N * (N - A)), h1, h2', ← pow_add]; exact hsmImpl) d
    have hidImpl : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have hvImpl := congrArg (S.w d) hidImpl
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at hvImpl
    exact xEqY_76 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) hvImpl)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, hNdImpl]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have hAle : ∀ d, S.w d A ≤ S.finsuppStrictBound A := fun d => by
    have hidImpl : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, hidImpl]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNdImpl d).le (hq d (hs1 d).le))
  have hCLeSetoidSmul : ∀ d, S.w d C ≤ S.finsuppStrictBound C := fun d => by
    have hidImpl : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, hidImpl]
    exact (Valuation.map_sub _ _ _).trans (max_le (hNdImpl d).le (hq d (hs2Impl d).le))
  have hDle : ∀ d, S.w d (A - C) ≤ S.finsuppStrictBound (A - C) := fun d => by
    have hidImpl : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, hidImpl]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, hs2Impl, max_self]))
  have n0 : ∀ {g : F}, S.finsuppStrictBound g = e → g ≠ 0 := fun hg =>
    S.finsuppStrictBound.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(yIdentityNeZeroIffEq S (n0 hA) hAle d).trans hA,
    (yIdentityNeZeroIffEq S (n0 hC) hCLeSetoidSmul d).trans hC,
    (yIdentityNeZeroIffEq S (n0 hAC) hDle d).trans hAC⟩

theorem mulIdentity_899 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hN : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) < maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hF : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) = maxWronskianRatio D S.finsuppStrictBound a ∧ S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3)) - (coordinateWronskian D a 2 3 / (a 2 * a 3))) = maxWronskianRatio D S.finsuppStrictBound a)
    (hS : ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![coordinateWronskian D a 2 3 / (a 2 * a 3), coordinateWronskian D a 1 3 / (a 1 * a 3), coordinateWronskian D a 1 2 / (a 1 * a 2)] f) = maxWronskianRatio D S.finsuppStrictBound a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hm := subIdentity_327 S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : coordinateWronskian D a 1 2 / (a 1 * a 2) =
      coordinateWronskian D a 1 3 / (a 1 * a 3) - coordinateWronskian D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [coordinateWronskian]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (coordinateWronskian D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2

theorem algebraMapLePow_11 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) (hC : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∧ X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  have hN := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powStrictBound_53 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
  have hM := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.algebraMapLtPow_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
  have hM2 := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.algebraMapLtPow arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hM
  have hF := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.mulIdentity_1517 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.maxIdentity_284 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 1 3 / (a 1 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧
      S.w d ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) * ((scaledDifferentialMinor D S.δ0 a 0 / a 0 ^ 3) - (coordinateWronskian D a 2 3 / (a 2 * a 3)))) ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    intro d
    by_cases h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1702 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1893 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.powBoundInProof_1853 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_2.mulIdentity_899 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := algebraMapInProof_108 pderivInProof_11 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, powBoundInProof_1792 S a _ X ht hB hO hC hR d⟩

theorem algebraMapIdentity_430 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.finsuppStrictBound g) :
    ∃ κ : K, S.finsuppStrictBound (algebraMap K F κ) = S.finsuppStrictBound g ∧ S.finsuppStrictBound (g - algebraMap K F κ) < S.finsuppStrictBound g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have hC0Impl : S.finsuppStrictBound (algebraMap K F c) ≠ 0 := by simpa using hC
  have hWLeD : ∀ d, S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := fun d =>
    finitePlaceMaximalIdealInjEq (by simpa using hC) hC0Impl (S.size d _) (by rw [S.const d c, S.hPrimrecSuccEqZero])
  have hpos : 0 < S.finsuppStrictBound (algebraMap K F c) := zero_lt_iff.mpr hC0Impl
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, hWLeD, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.finsuppStrictBound (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.finsuppStrictBound (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem algebraMapIdentity_362 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have extInProof_11 : maxCoordinateValuation S.finsuppStrictBound a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact extInProof_11 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact extInProof_11 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with hgdef
  have hg1 : S.finsuppStrictBound g = 1 := by rw [hgdef, map_div₀, hP, hR, div_self extInProof_11]
  obtain ⟨κ, hκ, hGBound_3⟩ := algebraMapIdentity_430 S g (div_ne_zero hP0 hR0Impl)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ hGBound_3
  have hCardEqBy_11 : S.finsuppStrictBound (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgdef]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self extInProof_11]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, hCardEqBy_11]; exact hGBound_3),
      hCardEqBy_11]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [hgdef]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr extInProof_11) hGBound_3

theorem algebraMapIdentity_553 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (h : ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j)) = maxWronskianRatio D S.finsuppStrictBound a ∧
      ∀ d, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have hNeInProof : coordinateWronskian D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, hGBound_3⟩ := algebraMapIdentity_430 S _ hNeInProof (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ hGBound_3⟩

namespace NoncongruentCase

theorem maxIdentity_277 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : maxCoordinateValuation w c = 0
  · exfalso
    apply h
    simp only [firstPairValuationRatio, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold firstPairValuationRatio at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem maxIdentity_107 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [maxCoordinateValuation]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem oneIdentity_367 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h8Impl

theorem maxEqDerivative (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    (∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a) ∧
    X = maxWronskianRatio D S.finsuppStrictBound a ^ 2 ∧ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a ∧
    ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.finsuppStrictBound ζ = 1 :=
    oneIdentity_367 S.finsuppStrictBound ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.finsuppStrictBound (subMemSubmodule a ζ q 0)) (S.finsuppStrictBound (subMemSubmodule a ζ q 1)) = maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a ζ q) :=
    fun q => maxIdentity_277 S.finsuppStrictBound _ (hA q)
  have key : ∀ q, maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (subMemSubmodule a ζ q 0)) (S.finsuppStrictBound (subMemSubmodule a ζ q 1)) := by
    intro q
    rw [hq q, maxIdentity_107 S.finsuppStrictBound a, maxIdentity_107 S.finsuppStrictBound (subMemSubmodule a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu, le_max_iff]
  have hle : ∀ i j, max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ j))
  have k1Impl : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (0, false)
  have k2Impl : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (0, true)
  have k3 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 2)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (1, false)
  have k4 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 1)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (1, true)
  have k5 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 3)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (2, false)
  have k6 : maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a 2)) (S.finsuppStrictBound (a 1)) := by
    simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hu] using key (2, true)
  have hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : xi2 D S.finsuppStrictBound S.δ0 a ζ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) = maxWronskianRatio D S.finsuppStrictBound a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have residueEqZero_2 : padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ = univSup_4 D S.finsuppStrictBound S.δ0 a := by
    unfold padicIntIffValuation
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → maxCoordinateValuation S.finsuppStrictBound a ≤ max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact k1Impl | exact k2Impl | exact k3 | exact k4 | exact k5 | exact k6
      | exact k1Impl.trans_eq (max_comm _ _) | exact k2Impl.trans_eq (max_comm _ _)
      | exact k3.trans_eq (max_comm _ _) | exact k4.trans_eq (max_comm _ _)
      | exact k5.trans_eq (max_comm _ _) | exact k6.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ univSup_4 D S.finsuppStrictBound S.δ0 a :=
          Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a)) (Finset.mem_univ k)
      _ = padicIntIffValuation D S.finsuppStrictBound S.δ0 a ζ := residueEqZero_2.symm
      _ ≤ S.finsuppStrictBound 2 * X := ho.2.2
      _ = S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by rw [hX]

theorem powIdentity_915 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = coordinateWronskian D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [coordinateWronskian]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem powStrictBound_110 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (coordinateWronskian D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * coordinateWronskian D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (hA0Impl : w (n ^ 2 + b 2 * coordinateWronskian D b 1 3 * (b 1 * coordinateWronskian D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * coordinateWronskian D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = coordinateWronskian D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have hidImpl := powIdentity_915 D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq hA0Impl
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have hBijectiveKerEqSpanEq : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have h6Impl : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 h6Impl) (not_lt.mpr hlt.le)
  have he2Impl : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hBijectiveKerEqSpanEq le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have hGEqPow : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have hSubDepLtOne : w g ≤ N ^ 8 := by
    rw [hGEqPow]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' hEquivEqBy le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hBijectiveKerEqSpanEq le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [hGEqPow]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' he2Impl le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' hEquivEqBy le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have hPowEqPowLePowRight_74 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ hSubDepLtOne hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t3Impl : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have univPiFinset : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowIdentity_52 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have ltOfLeOfNeSubAddCancel : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have algebraMapTrace := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) t3Impl) univPiFinset) ltOfLeOfNeSubAddCancel)
  have mvPowerSeries_4 : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowBound_142 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * coordinateWronskian D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA0Impl
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hPowBound_157 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * coordinateWronskian D b 3 1 * coordinateWronskian D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hallImpl : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [hidImpl]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ algebraMapTrace mvPowerSeries_4) hPowBound_142) hPowBound_157
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at hallImpl
    have h6Impl : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := hallImpl
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left h6Impl (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have hClosedBallMembership : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have hNeInProof : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ hClosedBallMembership
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr hNeInProof) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hValueNeZero_24 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr hClosedBallMembership) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' hValueNeZero_24)

theorem powIdentity_529 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  norm_num at h1
  linear_combination h1

theorem addIdentity_829 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedCoordinateMinor D b (δ ∘ b) 0 =
      δ (b 1) * coordinateWronskian D b 2 3 - δ (b 2) * coordinateWronskian D b 1 3 + δ (b 3) * coordinateWronskian D b 1 2 := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem addIdentity_1220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    deletedCoordinateMinor D b (δ ∘ b) 2 =
      δ (b 0) * coordinateWronskian D b 1 3 - δ (b 1) * coordinateWronskian D b 0 3 + δ (b 3) * coordinateWronskian D b 0 1 := by
  simp only [deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem matrixDetFinThreeEq_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat b) 0 = scaledDifferentialMinor D δ b 2 := by
  have e : deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) 0 = deletedCoordinateMinor D b (δ ∘ b) 2 := by
    simp only [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * deletedCoordinateMinor D (existsFrameFlat b) (δ ∘ existsFrameFlat b) 0 = 4 * deletedCoordinateMinor D b (δ ∘ b) 2
  rw [e]

theorem powIdentity_829 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * scaledDifferentialMinor D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * coordinateWronskian D b 1 3 - b 2 ^ 7 * scaledDifferentialMinor D δ b 0 := by
  show b 0 ^ 7 * (4 * deletedCoordinateMinor D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * deletedCoordinateMinor D b (δ ∘ b) 0)
  rw [addIdentity_829, addIdentity_1220]
  simp only [coordinateWronskian]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem existsFinCasesInl_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a j ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : deletedCoordinateMinor D (equivPermLam 1 a) (δ ∘ equivPermLam 1 a) 0 = -deletedCoordinateMinor D a (δ ∘ a) 1 := by
      simp only [deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedCoordinateMinor D (equivPermLam 1 a) (δ ∘ equivPermLam 1 a) 0 = -(4 * deletedCoordinateMinor D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (matrixDetFinThreeEq_12 D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : deletedCoordinateMinor D (equivPermLam 3 a) (δ ∘ equivPermLam 3 a) 0 = -deletedCoordinateMinor D a (δ ∘ a) 3 := by
      simp only [deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * deletedCoordinateMinor D (equivPermLam 3 a) (δ ∘ equivPermLam 3 a) 0 = -(4 * deletedCoordinateMinor D a (δ ∘ a) 3)
    rw [e]; ring

theorem powBoundInProof_1527 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (hb0Impl : w (b 0) = N) (hnA : maxCoordinateValuation w b = N) (h : derivativeInProof_2 D w δ b ≤ w 2 * E ^ 2) :
    w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [derivativeInProof_2, if_pos (by rw [hnA, hb0Impl]), hnA, equivPerm_6, map_div₀, map_pow, hb0Impl] at h
  have extInProof_21 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have e7Impl : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← e7Impl, div_mul_cancel₀ _ extInProof_21]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem powStrictBound_84 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
    S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have existsDenCast : ∀ k i, ∃ j, equivPermLam k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have hkN : ∀ k i, S.finsuppStrictBound (equivPermLam k a i) = maxCoordinateValuation S.finsuppStrictBound a := fun k i => by
    obtain ⟨j, hj⟩ := existsDenCast k i; rw [hj, hallImpl]
  have hDetFinThree_15 : ∀ k, maxCoordinateValuation S.finsuppStrictBound (equivPermLam k a) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro k
    show Finset.univ.sup (fun i => S.finsuppStrictBound (equivPermLam k a i)) = _
    rw [show (fun i => S.finsuppStrictBound (equivPermLam k a i)) = fun _ => maxCoordinateValuation S.finsuppStrictBound a from funext (hkN k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) =
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h1 := hplImpl 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.atTopAlgebraMap 0 1 (by decide) h1
  have hmi : ∀ j, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun j => by
    have h1 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j ≤ maxWronskianRatio D S.finsuppStrictBound a :=
      le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a j) = scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a j * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
      rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have hLeAntisymmIdentity_3 : ∀ k, equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have valuationCondition_95 : ∀ k, ∃ k', equivPermLam k' a = existsFrameFlat (equivPermLam k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := valuationCondition_95 k
  have hA0Impl := powBoundInProof_1527 D S.finsuppStrictBound S.δ0 (equivPermLam k a) _ _ inlInr (hkN k 0) (hDetFinThree_15 k) (hnuImpl k)
  have hA2 := powBoundInProof_1527 D S.finsuppStrictBound S.δ0 (existsFrameFlat (equivPermLam k a)) _ _ inlInr
    (by rw [← hk']; exact hkN k' 0) (by rw [← hk']; exact hDetFinThree_15 k')
    (by rw [← hk']; exact hnuImpl k')
  rw [matrixDetFinThreeEq_12] at hA2
  have hA2Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 2 ^ 2 + equivPermLam k a 3 * equivPermLam k a 0 *
      coordinateWronskian D (equivPermLam k a) 3 1 * coordinateWronskian D (equivPermLam k a) 0 1) ≤
      S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6) := hA2
  have hLtOfLtOfLeDistinct : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) ≤
      S.finsuppStrictBound 2 * (maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6) := by
    rw [show scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3) =
      scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
        coordinateWronskian D (equivPermLam k a) 2 3 by ring]
    exact hA0Impl
  have hq : S.finsuppStrictBound (coordinateWronskian D (equivPermLam k a) 1 3) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by
    obtain ⟨j, hj⟩ := existsDenCast k 1
    obtain ⟨j', hj'⟩ := existsDenCast k 3
    rw [show coordinateWronskian D (equivPermLam k a) 1 3 = coordinateWronskian D a j j' by simp only [coordinateWronskian, hj, hj']]
    exact hplImpl j j'
  have hn : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := existsFinCasesInl_2 D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity).1 (equivPermLam k a) (hLeAntisymmIdentity_3 k)
  rw [hDetFinThree_15 k] at hR
  have hD := powIdentity_529 D (equivPermLam k a) (hLeAntisymmIdentity_3 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt hLtOfLtOfLeDistinct (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 hE0) (pow_ne_zero 6 inlInr))) h2)
  · exact powStrictBound_110 D S.finsuppStrictBound (equivPermLam k a) _ _ _ _ _ (hkN k) hq hn h2 hE0 inlInr
      (hLeAntisymmIdentity_3 k) hD (powIdentity_829 D S.δ0 (equivPermLam k a) (hLeAntisymmIdentity_3 k) hD) hR hLtOfLtOfLeDistinct hA2Impl

theorem powEqZero_38 {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 x2Impl powBoundInProof_2 hAlgebraMapAlgebraicClosure_2 hByIdentity_105 hPowIdentity_46 hLtOfLeOfLtIdentity_3 u v : k) (hx1 : x1 ≠ 0) (hx2 : x2Impl ≠ 0)
    (heq : 1 + powBoundInProof_2 ^ 8 - x1 ^ 8 - x2Impl ^ 8 = 0)
    (mulLeAdd : hByIdentity_105 - (x1 ^ 7 * hPowIdentity_46 + x2Impl ^ 7 * hLtOfLeOfLtIdentity_3) = 0)
    (hMvPolynomialEqK : hLtOfLeOfLtIdentity_3 - x2Impl * hByIdentity_105 + powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 = 0)
    (hE1 : u ^ 2 + x2Impl * hPowIdentity_46 * (x1 * hLtOfLeOfLtIdentity_3) = 0)
    (hE2Impl : u * (1 - x2Impl ^ 4) - (1 - x1 ^ 4) * (x2Impl * hPowIdentity_46) = 0)
    (hPowBoundEqZero : v ^ 2 + powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 * -hLtOfLeOfLtIdentity_3 = 0)
    (powBoundInProof_1964 : v * (x1 ^ 4 - powBoundInProof_2 ^ 4) - (x1 ^ 4 - 1) * (powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2) = 0) :
    u * (1 - x1 ^ 4) - (1 - x2Impl ^ 4) * (x1 * hLtOfLeOfLtIdentity_3) = 0 := by
  by_cases hq : hPowIdentity_46 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination hE1
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : powBoundInProof_2 * hAlgebraMapAlgebraicClosure_2 = (x2Impl ^ 8 - 1) * hLtOfLeOfLtIdentity_3 := by linear_combination hMvPolynomialEqK + x2Impl * mulLeAdd
    have hB : v = hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) := by
      have h : (v - hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4)) ^ 2 = 0 := by
        linear_combination hPowBoundEqZero + hLtOfLeOfLtIdentity_3 * hA + hLtOfLeOfLtIdentity_3 * (x2Impl ^ 4 - 1) * (hLtOfLeOfLtIdentity_3 * x2Impl ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - powBoundInProof_2 ^ 4 = 1 - x2Impl ^ 4 := by
      have h : (x1 ^ 4 - powBoundInProof_2 ^ 4 - (1 - x2Impl ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * x2Impl ^ 4 - x1 ^ 4 * powBoundInProof_2 ^ 4 - x1 ^ 4 - x2Impl ^ 4 * powBoundInProof_2 ^ 4
          - x2Impl ^ 4 + powBoundInProof_2 ^ 8 + powBoundInProof_2 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) ^ 2) = 0 := by
      linear_combination -(powBoundInProof_1964 - v * hC - (1 - x2Impl ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - hLtOfLeOfLtIdentity_3 * (x1 ^ 4 - x2Impl ^ 4) * (x2Impl ^ 4 - 1) * h2
    have hE : hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) = 0 := by
      have h3 : hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (hLtOfLeOfLtIdentity_3 * (1 - x2Impl ^ 4)) ^ 2 = 0 := by linear_combination hLtOfLeOfLtIdentity_3 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : x2Impl * hPowIdentity_46 * (u * (1 - x1 ^ 4) - (1 - x2Impl ^ 4) * (x1 * hLtOfLeOfLtIdentity_3)) = 0 := by
      linear_combination u * hE2Impl - (1 - x2Impl ^ 4) * hE1 - hPowIdentity_46 * u * x2Impl * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem isLocalRingIff_8 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem isLocalRingNeZero_2 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem xIdentity_225 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem powStrictBound_93 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 x2Impl powBoundInProof_2 hNonnegativeEqKey_2 addIdentity_62 hNonnegativeEqKey hNonnegativeEqLeMaxRight m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w x2Impl = w x0) (hx3 : w powBoundInProof_2 = w x0)
    (hLe_131 : w hNonnegativeEqKey_2 ≤ w e) (hAddIdentityBound : w addIdentity_62 ≤ w e) (hPowBound_90 : w hNonnegativeEqKey ≤ w e) (hPowBound_93 : w hNonnegativeEqLeMaxRight ≤ w e)
    (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (mulLeAdd : x0 ^ 7 * addIdentity_62 = x1 ^ 7 * hNonnegativeEqKey + x2Impl ^ 7 * hNonnegativeEqLeMaxRight)
    (hMvPolynomialEqK : x0 * hNonnegativeEqLeMaxRight - x2Impl * addIdentity_62 + powBoundInProof_2 * hNonnegativeEqKey_2 = 0)
    (hE1 : w (m0 ^ 2 + x2Impl * hNonnegativeEqKey * (x1 * hNonnegativeEqLeMaxRight)) < (w e * w x0) ^ 2)
    (hE2Impl : w (m0 * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) < w e * w x0 ^ 5)
    (hPowBoundEqZero : w (m1 ^ 2 + powBoundInProof_2 * hNonnegativeEqKey_2 * (x0 * -hNonnegativeEqLeMaxRight)) < (w e * w x0) ^ 2)
    (powBoundInProof_1964 : w (m1 * (x1 ^ 4 - powBoundInProof_2 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (powBoundInProof_2 * hNonnegativeEqKey_2)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have hOverIdentity_2 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h1Impl
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h1Impl
    rw [Valuation.map_pow] at h3
    rw [hOverIdentity_2]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have hq1Impl : w (x2Impl * hNonnegativeEqKey * (x1 * hNonnegativeEqLeMaxRight)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hPowBound_90) (mul_le_mul' le_rfl hPowBound_93)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hq2Impl : w (powBoundInProof_2 * hNonnegativeEqKey_2 * (x0 * -hNonnegativeEqLeMaxRight)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl hLe_131) (mul_le_mul' le_rfl hPowBound_93)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨hMap_4, hHahnSeriesIdentity⟩ := xIdentity_225 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨hMap_6, hOneIdentity_12⟩ := xIdentity_225 w (x2Impl / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨hMap_26, hLamIdentity_3⟩ := xIdentity_225 w (powBoundInProof_2 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨detFinThree_28, hUnivBoundIdentity⟩ := xIdentity_225 w (hNonnegativeEqKey_2 / e) (hl _ _ he hLe_131)
  obtain ⟨detFinThree_23, hXIdentityAddIdentity⟩ := xIdentity_225 w (addIdentity_62 / e) (hl _ _ he hAddIdentityBound)
  obtain ⟨hMap_75, hQGt⟩ := xIdentity_225 w (hNonnegativeEqKey / e) (hl _ _ he hPowBound_90)
  obtain ⟨detFinThree_21, hLtIrreflIdentity⟩ := xIdentity_225 w (hNonnegativeEqLeMaxRight / e) (hl _ _ he hPowBound_93)
  obtain ⟨U, hU⟩ := xIdentity_225 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ hE1 hq1Impl))
  obtain ⟨V, hV⟩ := xIdentity_225 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ hPowBoundEqZero hq2Impl))
  have hX1EqMul : x1 = (hMap_4 : F) * x0 := by rw [hHahnSeriesIdentity]; exact hd _ _ hx0
  have hMulIdentity_405 : x2Impl = (hMap_6 : F) * x0 := by rw [hOneIdentity_12]; exact hd _ _ hx0
  have hPowBoundEqMul : powBoundInProof_2 = (hMap_26 : F) * x0 := by rw [hLamIdentity_3]; exact hd _ _ hx0
  have hMulIdentity_451 : hNonnegativeEqKey_2 = (detFinThree_28 : F) * e := by rw [hUnivBoundIdentity]; exact hd _ _ he
  have hAddIdentityEqMul : addIdentity_62 = (detFinThree_23 : F) * e := by rw [hXIdentityAddIdentity]; exact hd _ _ he
  have hMulIdentity_485 : hNonnegativeEqKey = (hMap_75 : F) * e := by rw [hQGt]; exact hd _ _ he
  have hMulIdentity_291 : hNonnegativeEqLeMaxRight = (detFinThree_21 : F) * e := by rw [hLtIrreflIdentity]; exact hd _ _ he
  have toFunFinsupp : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have eVImpl : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply isLocalRingNeZero_2
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have hsmImpl : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (isLocalRingIff_8 w y).2 h
  have hMulNeMulNeZero_4 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + hMap_26 ^ 8 - hMap_4 ^ 8 - hMap_6 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [hX1EqMul, hMulIdentity_405, hPowBoundEqMul]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (detFinThree_23 - (hMap_4 ^ 7 * hMap_75 + hMap_6 ^ 7 * detFinThree_21)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [hX1EqMul, hMulIdentity_405, hAddIdentityEqMul, hMulIdentity_485, hMulIdentity_291]; ring)
      (sub_eq_zero.2 mulLeAdd) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have addBound := hr (detFinThree_21 - hMap_6 * detFinThree_23 + hMap_26 * detFinThree_28) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [hMulIdentity_405, hPowBoundEqMul, hMulIdentity_451, hAddIdentityEqMul, hMulIdentity_291]; ring) hMvPolynomialEqK hMulNeMulNeZero_4)
  have zMod_4 := hr (U ^ 2 + hMap_6 * hMap_75 * (hMap_4 * detFinThree_21)) (by
    push_cast
    exact hsmImpl _ ((e * x0) ^ 2) _ _ (by simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_485, hMulIdentity_291]; ring) hE1
      (by rw [Valuation.map_pow, hOverIdentity_2]))
  have hboundaryEq := hr (U * (1 - hMap_6 ^ 4) - (1 - hMap_4 ^ 4) * (hMap_6 * hMap_75)) (by
    push_cast
    exact hsmImpl _ (e * x0 ^ 5) _ _ (by simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_485]; ring) hE2Impl
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have hideal := hr (V ^ 2 + hMap_26 * detFinThree_28 * -detFinThree_21) (by
    push_cast
    exact hsmImpl _ ((e * x0) ^ 2) _ _ (by simp only [eVImpl, hPowBoundEqMul, hMulIdentity_451, hMulIdentity_291]; ring) hPowBoundEqZero
      (by rw [Valuation.map_pow, hOverIdentity_2]))
  have baseInProof_2 := hr (V * (hMap_4 ^ 4 - hMap_26 ^ 4) - (hMap_4 ^ 4 - 1) * (hMap_26 * detFinThree_28)) (by
    push_cast
    exact hsmImpl _ (e * x0 ^ 5) _ _ (by simp only [eVImpl, hX1EqMul, hPowBoundEqMul, hMulIdentity_451]; ring) powBoundInProof_1964
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have baseInProof_4 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 addBound zMod_4 hboundaryEq hideal baseInProof_2 baseInProof_4
  have key := powEqZero_38 (by linear_combination baseInProof_4)
    (IsLocalRing.residue w.valuationSubring hMap_4) (IsLocalRing.residue w.valuationSubring hMap_6)
    (IsLocalRing.residue w.valuationSubring hMap_26) (IsLocalRing.residue w.valuationSubring detFinThree_28)
    (IsLocalRing.residue w.valuationSubring detFinThree_23) (IsLocalRing.residue w.valuationSubring hMap_75)
    (IsLocalRing.residue w.valuationSubring detFinThree_21) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 hMap_4 x1 hHahnSeriesIdentity hx1) (hu1 hMap_6 x2Impl hOneIdentity_12 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination addBound) (by linear_combination zMod_4) (by linear_combination hboundaryEq)
    (by linear_combination hideal) (by linear_combination baseInProof_2)
  have hT : w ((U * (1 - hMap_4 ^ 4) - (1 - hMap_6 ^ 4) * (hMap_4 * detFinThree_21) : w.valuationSubring) : F) < 1 :=
    (isLocalRingIff_8 w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight) =
      ((U : F) * (1 - hMap_4 ^ 4) - (1 - hMap_6 ^ 4) * (hMap_4 * detFinThree_21)) * (e * x0 ^ 5) := by
    simp only [toFunFinsupp, hX1EqMul, hMulIdentity_405, hMulIdentity_291]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem powStrictBound_114 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := by
  intro k
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have hmapImpl : ∀ k' i, ∃ j, equivPermLam k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]
  have hk : ∃ k', equivPermLam k' a = equivPermLam 1 (equivPermLam k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [equivPermLam, existsFrameFlat]⟩
  have hPowIdentity_350 : equivPermLam k a 0 ^ 8 + equivPermLam k a 3 ^ 8 = equivPermLam k a 1 ^ 8 + equivPermLam k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [equivPermLam, existsFrameFlat] <;>
      first | linear_combination h | linear_combination -h
  have hDb : equivPermLam k a 0 ^ 7 * D (equivPermLam k a 0) + equivPermLam k a 3 ^ 7 * D (equivPermLam k a 3) =
      equivPermLam k a 1 ^ 7 * D (equivPermLam k a 1) + equivPermLam k a 2 ^ 7 * D (equivPermLam k a 2) := by
    have h := congrArg D hPowIdentity_350
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have hPowIdentity_547 : equivPermLam k a 0 ^ 7 * coordinateWronskian D (equivPermLam k a) 0 3 =
      equivPermLam k a 1 ^ 7 * coordinateWronskian D (equivPermLam k a) 1 3 + equivPermLam k a 2 ^ 7 * coordinateWronskian D (equivPermLam k a) 2 3 := by
    simp only [coordinateWronskian]
    linear_combination D (equivPermLam k a 3) * hPowIdentity_350 - equivPermLam k a 3 * hDb
  have hDetFinThree_11 : equivPermLam k a 0 * coordinateWronskian D (equivPermLam k a) 2 3 - equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 0 3 +
      equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2 = 0 := by
    simp only [coordinateWronskian]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) =
      S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := hq
  have hle : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 = S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : coordinateWronskian D a q.1 q.2 ≠ 0 := by
    intro h0
    have h01Impl := hle 0 1
    rw [h0, Valuation.map_zero] at h01Impl
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm h01Impl zero_le))
  have hwb : ∀ i, S.finsuppStrictBound (equivPermLam k a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i => by
    obtain ⟨j, hj⟩ := hmapImpl k i
    rw [hj, hallImpl]
  have hb0Impl : equivPermLam k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (equivPermLam k a) i j) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := hmapImpl k i
    obtain ⟨j', hj⟩ := hmapImpl k j
    have h : coordinateWronskian D (equivPermLam k a) i j = coordinateWronskian D a i' j' := by simp only [coordinateWronskian, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 =
      (S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) * S.finsuppStrictBound (equivPermLam k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hc2Impl : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 =
      S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) * S.finsuppStrictBound (equivPermLam k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have algebraMapInProof_155 := powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
  obtain ⟨k', hk'⟩ := hk
  have H0 := algebraMapInProof_155 k
  have H1 := algebraMapInProof_155 k'
  rw [hk'] at H1
  have hAlgebraMapIdentity_81 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0 ^ 2 +
      equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2 * (equivPermLam k a 0 * coordinateWronskian D (equivPermLam k a) 3 2)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 := H1.1
  have submoduleZMod_23 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0 * (equivPermLam k a 1 ^ 4 - equivPermLam k a 3 ^ 4) -
      (equivPermLam k a 1 ^ 4 - equivPermLam k a 0 ^ 4) * (equivPermLam k a 3 * coordinateWronskian D (equivPermLam k a) 0 2)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := H1.2
  rw [show coordinateWronskian D (equivPermLam k a) 3 2 = -coordinateWronskian D (equivPermLam k a) 2 3 by simp only [coordinateWronskian]; ring] at hAlgebraMapIdentity_81
  rw [hc1] at hAlgebraMapIdentity_81
  rw [hc2Impl] at submoduleZMod_23
  have hPowBound_118 := H0.1
  have hDetFinThree_21 := H0.2
  rw [hc1] at hPowBound_118
  rw [hc2Impl] at hDetFinThree_21
  have hfin := powStrictBound_93 S.finsuppStrictBound h2 (equivPermLam k a 0) (equivPermLam k a 1) (equivPermLam k a 2)
    (equivPermLam k a 3) (coordinateWronskian D (equivPermLam k a) 0 2) (coordinateWronskian D (equivPermLam k a) 0 3) (coordinateWronskian D (equivPermLam k a) 1 3)
    (coordinateWronskian D (equivPermLam k a) 2 3) (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0) (scaledDifferentialMinor D S.δ0 (equivPermLam 1 (equivPermLam k a)) 0)
    (coordinateWronskian D a q.1 q.2) hb0Impl he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (hplImpl 0 2) (hplImpl 0 3) (hplImpl 1 3) (hplImpl 2 3) hPowIdentity_350 hPowIdentity_547 hDetFinThree_11 hPowBound_118 hDetFinThree_21 hAlgebraMapIdentity_81 submoduleZMod_23
  rw [← hc2Impl] at hfin
  exact hfin

theorem powIdentity_643 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem powIdentity_1015 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hPowLeX_3 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hy4Impl : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have extInProof_11 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hValuationIdentity_22 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt extInProof_11
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr hValuationIdentity_22)

theorem powIdentity_685 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have hPowLeX_3 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have hy4Impl : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le hPowLeX_3 hy4Impl)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have hNDistinct : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' hPowLeX_3 hy4Impl)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
  have hValuationIdentity_22 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at hValuationIdentity_22
  exact absurd h (not_le.mpr hValuationIdentity_22)

theorem powIdentity_607 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a) :
    S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have hfull : ∀ i, i ≠ k → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i hi => by
    have h := pairInProof_27 i k hi
    rcases le_total (S.finsuppStrictBound (a k)) (S.finsuppStrictBound (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← hfull i hi]; simpa using hs.ne i
  have hMap_11 := fun i (hi : i ≠ k) => powIdentity_643 S.finsuppStrictBound (hfull i hi) hk
  have sub := fun i j => powIdentity_1015 S.finsuppStrictBound hN (hle i) (hle j)
  have add := fun i j => powIdentity_685 S.finsuppStrictBound h2 hN (hle i) (hle j)
  have hPermIdentity : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hPowEqLinearCombination : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have e12Impl : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases hPowLeT_2 with rfl | rfl | rfl | rfl
  · have hcoordEach := hMap_11 1 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ hcoordEach.1).trans hcoordEach.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
    · rw [e12Impl]; exact ((Valuation.map_add_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge
    · rw [hPowEqLinearCombination]; exact ((Valuation.map_sub_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have hcoordEach := hMap_11 1 (by decide); have hscalarImpl := hMap_11 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [hPermIdentity]; exact ((Valuation.map_sub_eq_of_lt_right _ hscalarImpl.1).trans hscalarImpl.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ hcoordEach.1).trans hcoordEach.2).ge
  · have subfieldInProof_4 := hMap_11 0 (by decide); have hcoordEach := hMap_11 1 (by decide); have NumberFieldLamCondition := hMap_11 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [hPermIdentity]; exact ((Valuation.map_sub_eq_of_lt_left _ NumberFieldLamCondition.1).trans NumberFieldLamCondition.2).ge
    · rw [hPowEqLinearCombination]; exact ((Valuation.map_sub_eq_of_lt_left _ hcoordEach.1).trans hcoordEach.2).ge
    · rw [e12Impl]; exact ((Valuation.map_add_eq_of_lt_left _ subfieldInProof_4.1).trans subfieldInProof_4.2).ge

theorem subLtN {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have inlInr : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left inlInr h2) inlInr
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem subLtN_2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine subLtN w h2 x y N hx hy ?_
  exact subLtN w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem mapMulMulLeMulOfNonnegRightLt {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have hnPImpl : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have injectiveAlgebraMap_27 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hnPImpl h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at injectiveAlgebraMap_27
    exact absurd injectiveAlgebraMap_27 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem nIdentity_48 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : maxCoordinateValuation w b = N := by
  unfold maxCoordinateValuation
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem unfoldLeAntisymmEq_40 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (a ∘ σ) = maxWronskianRatio D w a := by
  have hn : maxCoordinateValuation w (a ∘ σ) = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [coordinateWronskian, hσ] using this

theorem keyFinCasesEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (equivPermLam k a) 0) = w (scaledDifferentialMinor D δ a k) := by
  have key : scaledDifferentialMinor D δ (equivPermLam k a) 0 = scaledDifferentialMinor D δ a k ∨ scaledDifferentialMinor D δ (equivPermLam k a) 0 = -scaledDifferentialMinor D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold scaledDifferentialMinor; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
      | (right; unfold scaledDifferentialMinor; rw [← mul_neg]; congr 1
         simp [deletedCoordinateMinor, Matrix.det_fin_three, equivPermLam, existsFrameFlat, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem keyFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k) = w (scaledDifferentialMinor D δ a (![0, 2, 1, 3] k)) := by
  have key : scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k = scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDifferentialMinor D δ (a ∘ ![0, 2, 1, 3]) k = -scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem powIdentity_999 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (hplImpl : ∀ i j, w (coordinateWronskian D b i j) ≤ E * N ^ 2) (hn : w (scaledDifferentialMinor D δ b 0) ≤ E * N ^ 3)
    (h1 : w (scaledDifferentialMinor D δ b 0 ^ 2 + (b 2 * coordinateWronskian D b 1 3) * (b 1 * coordinateWronskian D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (scaledDifferentialMinor D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * coordinateWronskian D b 1 3)) <
      E * N ^ 7)
    (h3 : w (scaledDifferentialMinor D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * coordinateWronskian D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (coordinateWronskian D b 2 3) < E * N ^ 2 ∧ w (scaledDifferentialMinor D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (coordinateWronskian D b 1 3) < E * N ^ 2 ∧ w (scaledDifferentialMinor D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have hPowEqMulPow_2 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have hPowEqMulAssoc_6 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have e3Impl : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * coordinateWronskian D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, e3Impl]
    exact mul_le_mul_of_nonneg_left (hplImpl j k) zero_le'
  have finsuppSingle_53 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, e3Impl] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [hPowEqMulPow_2] at h1
  rw [hPowEqMulAssoc_6] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := mapMulMulLeMulOfNonnegRightLt w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨finsuppSingle_53 1 _ hC, hn'⟩
  · have h1Impl : w (scaledDifferentialMinor D δ b 0 ^ 2 + (b 1 * coordinateWronskian D b 2 3) * (b 2 * coordinateWronskian D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := mapMulMulLeMulOfNonnegRightLt w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h1Impl h2
    exact ⟨finsuppSingle_53 2 _ hC, hn'⟩

theorem nIdentityMaxSelf {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ maxWronskianRatio D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (h01Impl : w (coordinateWronskian D b 0 1) < E * N ^ 2)
    (h23 : w (coordinateWronskian D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (scaledDifferentialMinor D δ b k) < E * N ^ 3) :
    ToMultisetCondition D w δ b := by
  have hnA : maxCoordinateValuation w b = N := nIdentity_48 w b N hb
  have hem : firstPairValuationRatio w b = 1 := by
    rw [firstPairValuationRatio, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold ToMultisetCondition
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (existsFrameFlat b i) = N := by
      intro i
      fin_cases i <;> simp [existsFrameFlat, hb]
    rw [firstPairValuationRatio, nIdentity_48 w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [eighthPowerGapRatio, eighthPowerDifference, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [pairedWronskianRatio, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt h01Impl h23
  · refine lt_of_lt_of_le ?_ hep
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [scaledMinorValuationRatio, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem powIdentity_721 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7) :
    S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  obtain ⟨N, hNdImpl⟩ : ∃ N, maxCoordinateValuation S.finsuppStrictBound a = N := ⟨_, rfl⟩
  obtain ⟨E, detFinThree_13⟩ : ∃ E, maxWronskianRatio D S.finsuppStrictBound a = E := ⟨_, rfl⟩
  rw [hNdImpl] at hallImpl hO detFinThree_14 hr3Impl ⊢
  rw [detFinThree_13] at hjm detFinThree_14 hr3Impl
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have inlInr : N ≠ 0 := by
    rw [← hallImpl 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr inlInr
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← detFinThree_13, maxWronskianRatio, hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hMaxEqBy : 0 < E := by
    have h01Impl : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := by simpa using hs.atTopAlgebraMap 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => h01Impl (le_antisymm ?_ zero_le')
    simpa [hE] using hplImpl 0 1
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [scaledMinorValuationRatio, hNdImpl, div_le_iff₀ (pow_pos hN 3)] at this
  have frameInProof_4 : ∀ i, S.finsuppStrictBound (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hle : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (frameInProof_4 i).le (frameInProof_4 j).le)
  have h8Impl : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 → S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.finsuppStrictBound (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (frameInProof_4 i).le (frameInProof_4 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.finsuppStrictBound (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.finsuppStrictBound (a i ^ 8 - a j ^ 8) < N ^ 8 → S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine subLtN S.finsuppStrictBound h2 _ _ (N ^ 4) (frameInProof_4 i).le (frameInProof_4 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) < N ^ 4 → S.finsuppStrictBound (a i - a j) < N := fun i j h =>
    subLtN_2 S.finsuppStrictBound h2 _ _ N (hallImpl i).le (hallImpl j).le h
  have eReal_13 : ¬ (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have hPowBound_74 : S.finsuppStrictBound (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (h8Impl 0 2 hR))
      rw [Valuation.map_neg]
      exact h8Impl 0 1 hP
    have hd : ∀ i, S.finsuppStrictBound (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 hPowBound_74
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have permInProof_11 : ∀ k, ∃ σ : Fin 4 → Fin 4, equivPermLam k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => powIdentity_999 D S.finsuppStrictBound S.δ0 (equivPermLam k a) E N hMaxEqBy hN
    (by obtain ⟨σ, hσ⟩ := permInProof_11 k; rw [hσ]; exact fun i => hallImpl (σ i))
    (by obtain ⟨σ, hσ⟩ := permInProof_11 k; rw [hσ]; exact fun i j => hplImpl (σ i) (σ j))
    (by rw [keyFinCasesEq_2]; exact hmi k) (detFinThree_14 k).1 (detFinThree_14 k).2 (hr3Impl k)
  have hPf : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hP := lt_of_le_of_ne (hle 0 1) hNeInProof
    have hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact eReal_13 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact h8Impl 0 1 hP
    have h13 : S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨q2Impl, prodEqMul⟩ := (hI 2).1
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, maxLeMaxRightMap⟩ := (hI 3).1
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [keyFinCasesEq_2] at m0 m1 prodEqMul maxLeMaxRightMap
    have hNonnegativeEqLeMaxRight : S.finsuppStrictBound (coordinateWronskian D a 2 3) < E * N ^ 2 := q0
    have invPosCastPosLt : S.finsuppStrictBound (coordinateWronskian D a 0 1) < E * N ^ 2 := q2Impl
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : subMemSubmodule a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine nIdentityMaxSelf D S.finsuppStrictBound S.δ0 a E N hMaxEqBy hN hallImpl detFinThree_13.ge (h8Impl 0 1 hP) invPosCastPosLt hNonnegativeEqLeMaxRight ?_
    intro k
    fin_cases k
    exacts [m0, m1, prodEqMul, maxLeMaxRightMap]
  have hSubalgebraEndMembership : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hR := lt_of_le_of_ne (hle 0 2) hNeInProof
    have h31 : S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact h8Impl 0 2 hR
    have h23 : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨q1Impl, m1⟩ := (hI 1).2
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, prodEqMul⟩ := (hI 2).2
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, maxLeMaxRightMap⟩ := (hI 3).2
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.finsuppStrictBound (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [keyFinCasesEq_2] at m0 m1 prodEqMul maxLeMaxRightMap
    have hm : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, prodEqMul, maxLeMaxRightMap]
    have hNonnegativeEqKey : S.finsuppStrictBound (coordinateWronskian D a 1 3) < E * N ^ 2 := q0
    have hNonnegativeEqKey_2 : S.finsuppStrictBound (coordinateWronskian D a 0 2) < E * N ^ 2 := q1Impl
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : subMemSubmodule a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := unfoldLeAntisymmEq_40 D S.finsuppStrictBound a _ hσ
    refine nIdentityMaxSelf D S.finsuppStrictBound S.δ0 _ E N hMaxEqBy hN (fun i => hallImpl _) (hep.trans detFinThree_13).ge
      (by show S.finsuppStrictBound (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact h8Impl 0 2 hR) hNonnegativeEqKey_2 hNonnegativeEqKey ?_
    intro k
    rw [keyFinCasesEq]
    exact hm _
  exact ⟨hPf, hSubalgebraEndMembership⟩

theorem mulStrictBound_16 {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem nIdentity_42 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : maxCoordinateValuation w c = N := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem oneIdentity_404 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : firstPairValuationRatio w c = 1 := by
  unfold firstPairValuationRatio
  rw [nIdentity_42 w c N h, h 0, h 1, max_self, div_self hN]

theorem powBoundInProof_1518 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem yBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : maxCoordinateValuation w a ≠ 0)
    (h : ∀ i j, w (coordinateWronskian D a i j) ≤ Y * maxCoordinateValuation w a ^ 2) : maxWronskianRatio D w a ≤ Y := by
  unfold maxWronskianRatio
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem powBoundInProof_1302 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : maxCoordinateValuation w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : coordinateWronskian D c i j = coordinateWronskian D a i' j' := by simp only [coordinateWronskian, hi, hj]
  rw [e]
  exact powBoundInProof_1518 D w a hN i' j'

theorem existsFinCases_2 {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]

theorem mulIdentity_906 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    coordinateWronskian D (fun k => c k * a (σ k)) i j = c i * c j * coordinateWronskian D a (σ i) (σ j) := by
  simp only [coordinateWronskian, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem mulLePow_98 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem mulLtPow_6 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact mulStrictBound_16 hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem mulLtN {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem subLtT {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := mulStrictBound_16 hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem subStrictBound_16 {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (hRP : w (R - P) < M) (hAb : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have hM0Impl : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact hRP), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' hAb le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right hM0Impl).1 h1
  have hsmImpl : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact mulStrictBound_16 hn hRP hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 hsmImpl
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hM0Impl).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 hsmImpl
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left hM0Impl).1 h
theorem mulLtOne_12 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have hw2Impl : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 memComplSingletonIff)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have haddImpl : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h8Impl
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have hAlgebraMapIdentity_32 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, hAlgebraMapIdentity_32, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [hAlgebraMapIdentity_32, hs] at e1
  have e2 := haddImpl 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have e3Impl := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at e3Impl
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have t3Impl : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) hd1Impl
        _ = w 2 * w 2 := by rw [mul_one]
    have univPiFinset : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ e3Impl e1) t2) t3Impl) univPiFinset
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left hw2Impl).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have hOneLeInvIdentity : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have key2Impl : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [key2Impl]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have t3Impl : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) t3Impl) hOneLeInvIdentity
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem mulStrictBound_41 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem mulEqPow_71 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ (equivPermLam 0 a) 0) - equivPermLam 0 a 2 * coordinateWronskian D (equivPermLam 0 a) 1 3) -
      ζ * (coordinateWronskian D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        coordinateWronskian D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        coordinateWronskian D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqAdd_136 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (scaledDifferentialMinor D δ (equivPermLam 3 a) 0 - equivPermLam 3 a 2 * coordinateWronskian D (equivPermLam 3 a) 1 3) +
      coordinateWronskian D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqPow_87 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(scaledDifferentialMinor D δ (equivPermLam 2 a) 0) - equivPermLam 2 a 2 * coordinateWronskian D (equivPermLam 2 a) 1 3) +
      ζ * (coordinateWronskian D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        coordinateWronskian D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        coordinateWronskian D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem mulEqAdd_95 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 2 * coordinateWronskian D (equivPermLam 1 a) 1 3) -
      coordinateWronskian D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, equivPermLam, existsFrameFlat, coordinateWronskian, hD]
  ring

theorem powIdentity_710 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7) :
    S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  set w := S.finsuppStrictBound with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with aevalInProof_102
  set N := maxCoordinateValuation w a with hXIdentity_2
  set E := maxWronskianRatio D w a with hBallIdentity_2
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hA0Impl : IsHomogeneousSubalgebraCondition 2 w δ := S.subgroupEquivIdentity
  have hZBound_5 : ζ ^ 8 = -1 := by rw [aevalInProof_102, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hZBound_5, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h8Impl
  have aevalMvPolynomial_21 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, aevalInProof_102, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ E * N ^ 2 := powBoundInProof_1518 D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have hPowBound_4 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hLeTransIdentity_84 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hallImpl 1]))
      (le_of_eq (by rw [map_pow, hallImpl 2]))
  by_contra hNeInProof
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne hLeTransIdentity_84 hNeInProof
  obtain ⟨h01Impl, hAddSubgroupBound⟩ := powIdentity_721 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX
    hjm hnuImpl hallImpl detFinThree_14 hr3Impl
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have htwImpl : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 hNDistinct
      _ = N ^ 8 := one_mul _
  have hPowEqMulLeMulOfNonnegRight_7 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (htwImpl _ _ (hallImpl 1) (hallImpl 2))
  have hAddNeZero_2 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (htwImpl _ _ (hallImpl 1) (hallImpl 2)))
        (htwImpl _ _ (hallImpl 0) (hallImpl 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [hAddSubgroupBound]; exact hAddNeZero_2
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, hAddSubgroupBound]
  have coneInProof_46 : ∀ kkImpl : Fin 4, w (equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 1 ^ 4) = N ^ 4 := by
    intro kkImpl
    fin_cases kkImpl <;> simp [equivPermLam, existsFrameFlat] <;>
      first | exact h01Impl | exact h23 | (rw [Valuation.map_sub_swap]; exact h01Impl) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have hDetFinThree_34 : ∀ kkImpl : Fin 4, w ((equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 2 ^ 4) -
      (equivPermLam kkImpl a 0 ^ 4 - equivPermLam kkImpl a 1 ^ 4)) < N ^ 4 := by
    intro kkImpl
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases kkImpl <;> simp [equivPermLam, existsFrameFlat] <;>
      first | exact hlt | exact hAddNeZero_2 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact hAddNeZero_2)
  have hkN : ∀ kkImpl i, w (equivPermLam kkImpl a i) = N := by
    intro kkImpl i
    obtain ⟨j, hj⟩ := existsFinCases_2 a kkImpl i
    rw [hj]; exact hallImpl j
  have hPowIdentity_218 : ∀ kkImpl i j, w (coordinateWronskian D (equivPermLam kkImpl a) i j) ≤ E * N ^ 2 := fun kkImpl =>
    powBoundInProof_1302 D w a (equivPermLam kkImpl a) hN (existsFinCases_2 a kkImpl)
  have hCoefEqSumNonneg : ∀ kkImpl, w (equivPermLam kkImpl a 2 * coordinateWronskian D (equivPermLam kkImpl a) 1 3) ≤ E * N ^ 3 := fun kkImpl =>
    mulLePow_98 w _ _ N E (hkN kkImpl 2) (hPowIdentity_218 kkImpl 1 3)
  have hrel : ∀ kkImpl, w (scaledDifferentialMinor D δ (equivPermLam kkImpl a) 0 - equivPermLam kkImpl a 2 * coordinateWronskian D (equivPermLam kkImpl a) 1 3) <
      E * N ^ 3 ∧ w (scaledDifferentialMinor D δ (equivPermLam kkImpl a) 0 - equivPermLam kkImpl a 1 * coordinateWronskian D (equivPermLam kkImpl a) 2 3) <
      E * N ^ 3 := by
    intro kkImpl
    have e7Impl : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (detFinThree_14 kkImpl).2
    have h3Impl := hr3Impl kkImpl
    rw [e7Impl] at h2' h3Impl
    exact subStrictBound_16 w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (coneInProof_46 kkImpl)
      (hDetFinThree_34 kkImpl) (hCoefEqSumNonneg kkImpl) h2' h3Impl
  have hPowEqBy_553 : w (coordinateWronskian D a 1 2) < E * N ^ 2 := by
    obtain ⟨hLtOfLtOfLeDistinct, hAlgebraMapNeMapZero⟩ := hrel 0
    have e : a 3 * coordinateWronskian D a 1 2 =
        (scaledDifferentialMinor D δ (equivPermLam 0 a) 0 - equivPermLam 0 a 1 * coordinateWronskian D (equivPermLam 0 a) 2 3) -
        (scaledDifferentialMinor D δ (equivPermLam 0 a) 0 - equivPermLam 0 a 2 * coordinateWronskian D (equivPermLam 0 a) 1 3) := by
      simp only [equivPermLam, coordinateWronskian, Matrix.cons_val_zero]; ring
    have h : w (a 3 * coordinateWronskian D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hAlgebraMapNeMapZero hLtOfLtOfLeDistinct
    rw [map_mul, hallImpl 3, hPowBound_4] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hPowEqBy_326 : w (coordinateWronskian D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, hcomapImpl⟩ := hrel 1
    have e : a 2 * coordinateWronskian D a 0 3 =
        (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 1 * coordinateWronskian D (equivPermLam 1 a) 2 3) -
        (scaledDifferentialMinor D δ (equivPermLam 1 a) 0 - equivPermLam 1 a 2 * coordinateWronskian D (equivPermLam 1 a) 1 3) := by
      simp [equivPermLam, coordinateWronskian]; ring
    have h : w (a 2 * coordinateWronskian D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ hcomapImpl hA1
    rw [map_mul, hallImpl 2, hPowBound_4] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := mulLtOne_12 w δ ζ h2 memComplSingletonIff hA0Impl hZBound_5
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← hallImpl 1]
    exact mulStrictBound_41 w δ ζ (a 1) h2 hA0Impl hζ (by rw [hallImpl 1]; exact hN)
  have hMulEqBy_36 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← hallImpl 3]
    exact mulStrictBound_41 w δ ζ (a 3) h2 hA0Impl hζ (by rw [hallImpl 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    mulLtN w _ _ N hN (hallImpl i) hu
  have smImpl : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => mulLtPow_6 w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have hz1Impl : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [mulEqPow_71 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact subLtT w _ _ _ h2 hT (hrel 0).1 (hCoefEqSumNonneg 0)
    · rw [hz1Impl]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (smImpl _ _ (hplImpl 1 3) (hau 2))
        (smImpl _ _ (hplImpl 1 2) hMulEqBy_36)) (smImpl _ _ (hplImpl 2 3) hr1)
  have hm1 : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [mulEqAdd_136 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz1Impl]; exact (hrel 3).1
    · exact smImpl _ _ (hplImpl 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have hm2Impl : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [mulEqPow_87 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact subLtT w _ _ _ h2 hT (hrel 2).1 (hCoefEqSumNonneg 2)
    · rw [hz1Impl]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (smImpl _ _ (hplImpl 1 3) (hau 0))
        (smImpl _ _ (hplImpl 1 0) hMulEqBy_36)) (smImpl _ _ (hplImpl 0 3) hr1)
  have hMBound : w (scaledDifferentialMinor D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [mulEqAdd_95 D δ a ζ aevalMvPolynomial_21]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz1Impl]; exact (hrel 1).1
    · exact smImpl _ _ (hplImpl 0 2) (Valuation.map_add_lt _ (hau 3) hMulEqBy_36)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with hBEqMatrix
  have isIntegralAdjoin_72 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [hBEqMatrix, hz1Impl, hallImpl]
  have hMem_21 : maxCoordinateValuation w b = N := nIdentity_42 w b N isIntegralAdjoin_72
  have hem : firstPairValuationRatio w b = 1 := oneIdentity_404 w b N isIntegralAdjoin_72 hN
  have valuationCondition_95 : ∀ i, w (existsFrameFlat b i) = N := by
    intro i
    fin_cases i <;> simp [existsFrameFlat, isIntegralAdjoin_72]
  have hComputableGt : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [aevalInProof_102]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have rangeConsConsEmpty : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [hBEqMatrix]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (coordinateWronskian D b i j) =
      w (coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, mulIdentity_906 D a _ _ hComputableGt, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have hPowEqBy_113 : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * N ^ 2 := by
    intro i j
    rw [← hMem_21]
    exact powBoundInProof_1518 D w b (by rw [hMem_21]; exact hN) i j
  have hEb : E ≤ maxWronskianRatio D w b := by
    refine yBound_7 D w a (maxWronskianRatio D w b) hN fun i j => ?_
    have h := hPowEqBy_113 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, rangeConsConsEmpty, rangeConsConsEmpty] at h
  have hnn : pairedWronskianRatio D w b < maxWronskianRatio D w b := by
    unfold pairedWronskianRatio
    rw [hMem_21, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (coordinateWronskian D a 2 1) = w (coordinateWronskian D a 1 2) := by
      rw [show coordinateWronskian D a 2 1 = -coordinateWronskian D a 1 2 by unfold coordinateWronskian; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (coordinateWronskian D a 0 3) < E * N ^ 2 from hPowEqBy_326) (mul_le_mul' hEb le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' hEb le_rfl)
      show w (coordinateWronskian D a 2 1) < E * N ^ 2
      rw [h21]; exact hPowEqBy_553
  have hByIdentity_333 : maxScaledMinorRatio D w δ b < maxWronskianRatio D w b := by
    refine lt_of_lt_of_le ?_ hEb
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold scaledMinorValuationRatio
    rw [hMem_21, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact hm2Impl
    · exact hMBound
  unfold ToMultisetCondition
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨oneIdentity_404 w (existsFrameFlat b) N valuationCondition_95 hN, ?_, hnn, hByIdentity_333⟩
  unfold eighthPowerGapRatio
  rw [hMem_21, div_lt_one₀ hNDistinct]
  have hbe : eighthPowerDifference b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, hZBound_5]
    linear_combination hs.eq
  rw [hbe]
  exact hPowEqMulLeMulOfNonnegRight_7

theorem mulStrictBound_31 {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem cLtD {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem mulLtM {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact mulStrictBound_31 hy h2 hM
    _ = M := one_mul M

theorem powIdentity_589 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have hQ2Impl : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← hQ2Impl]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, hQ2Impl]
  exact mulLtM w h2 hy (pow_ne_zero _ hM)

theorem mulLtE_2 {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have hidImpl : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [hidImpl]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact cLtD (by simpa using h2) hM

theorem mulLtE {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have hidImpl : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [hidImpl]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact mulLtM w h2 (by rw [map_mul]; exact he) hE

theorem lamGtLtE {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e lamGt generalPositionGt hPowIdentity_18 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w generalPositionGt ≤ E)
    (hx : w (x - e * (lamGt + generalPositionGt)) < E) (hy : w (y - e * (generalPositionGt + hPowIdentity_18)) < E) :
    w (x + y - e * (lamGt + hPowIdentity_18)) < E := by
  have hidImpl : x + y - e * (lamGt + hPowIdentity_18) =
      (x - e * (lamGt + generalPositionGt)) + (y - e * (generalPositionGt + hPowIdentity_18)) + 2 * (e * generalPositionGt) := by ring
  rw [hidImpl]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (mulLtM w h2 (by rw [map_mul]; exact he) hE)

theorem powStrictBound_55 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 x2Impl powBoundInProof_2 hNonnegativeEqKey hNonnegativeEqLeMaxRight n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w x2Impl = N) (hx3 : w powBoundInProof_2 = N)
    (heq : x0 ^ 8 + powBoundInProof_2 ^ 8 = x1 ^ 8 + x2Impl ^ 8)
    (hPowBound_90 : w hNonnegativeEqKey ≤ E * N ^ 2) (hPowBound_93 : w hNonnegativeEqLeMaxRight ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) < E * N ^ 7) :
    w (hNonnegativeEqKey / (x1 * powBoundInProof_2) * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - hNonnegativeEqLeMaxRight / (x2Impl * powBoundInProof_2) * (x1 ^ 8 + powBoundInProof_2 ^ 8)) <
      E * N ^ 8 := by
  have hNeInProof : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have h8Impl : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - x2Impl ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have hHahnSeriesIdentity : w (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (h8Impl hx3).le) (h8Impl hx1).le
  have hOneIdentity_12 : w (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (h8Impl hx3).le) (h8Impl hx2).le
  have hA : w (x2Impl * hNonnegativeEqKey) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w hNonnegativeEqKey ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hPowBound_90
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * hNonnegativeEqLeMaxRight) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w hNonnegativeEqLeMaxRight ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) hPowBound_93
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hZImpl : w (x2Impl * hNonnegativeEqKey * (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) -
      x1 * hNonnegativeEqLeMaxRight * (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8)) ≤ E * N ^ 11 := by
    have e11 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← e11]; exact mul_le_mul' hA hHahnSeriesIdentity
    · rw [map_mul, ← e11]; exact mul_le_mul' hC hOneIdentity_12
  have e11 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have primesInProof_23 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8)) < E * N ^ 11 := by
    have hidImpl : x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - x2Impl ^ 4) - (x0 ^ 4 - x1 ^ 4) * (x2Impl * hNonnegativeEqKey)) +
        (x0 ^ 4 - x2Impl ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - x2Impl ^ 4) * (x1 * hNonnegativeEqLeMaxRight)) +
        2 * (x2Impl * hNonnegativeEqKey * (x0 ^ 4 * x1 ^ 4 + powBoundInProof_2 ^ 8 - x1 ^ 8) -
          x1 * hNonnegativeEqLeMaxRight * (x0 ^ 4 * x2Impl ^ 4 + powBoundInProof_2 ^ 8 - x2Impl ^ 8)) := by
      linear_combination (x1 * hNonnegativeEqLeMaxRight - x2Impl * hNonnegativeEqKey) * heq
    rw [hidImpl]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (mulLtM w h2 hZImpl primesInProof_23)
    · rw [map_mul, Valuation.map_neg, ← e11]
      exact mulStrictBound_31 hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← e11]
      exact mulStrictBound_31 hR h3 (pow_ne_zero _ hN)
  have hdivImpl : (hNonnegativeEqKey / (x1 * powBoundInProof_2) * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - hNonnegativeEqLeMaxRight / (x2Impl * powBoundInProof_2) * (x1 ^ 8 + powBoundInProof_2 ^ 8)) *
      (x1 * x2Impl * powBoundInProof_2) = x2Impl * hNonnegativeEqKey * (x2Impl ^ 8 + powBoundInProof_2 ^ 8) - x1 * hNonnegativeEqLeMaxRight * (x1 ^ 8 + powBoundInProof_2 ^ 8) := by
    field_simp [hNeInProof hx1, hNeInProof hx2, hNeInProof hx3]
  have hPowIdentity_11 : w (x1 * x2Impl * powBoundInProof_2) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← hdivImpl, map_mul, hPowIdentity_11] at hX
  apply cLtD (a := N ^ 3) _ (pow_ne_zero _ hN)
  have e3Impl : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [e3Impl, mul_comm (N ^ 3)]
  exact hX

theorem powIdentity_1076 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (detFinThree_14 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
        (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
      S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (hr3Impl : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) -
        (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
          maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) :
    ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  set N := maxCoordinateValuation S.finsuppStrictBound a with hNdImpl
  set E := maxWronskianRatio D S.finsuppStrictBound a with detFinThree_13
  have hN : N ≠ 0 := by rw [← hallImpl 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    have hEImpl : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) / N ^ 2 := rfl
    rw [hEImpl]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have h01Impl := hplImpl 0 1
    rw [h0, zero_mul] at h01Impl
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h01Impl zero_le'))
  have h4 : ∀ i, S.finsuppStrictBound (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have h8Impl : ∀ i, S.finsuppStrictBound (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, hallImpl]
  have hm : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have hLeAntisymmIdentity_2 : S.finsuppStrictBound (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.1 (hm 0 1).le (by ring)
  have hLeAntisymmIdentity_4 : S.finsuppStrictBound (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (h8Impl 3).le) (h8Impl 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hPowIdentity_921 : S.finsuppStrictBound (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.1 (hm 0 2).le (by ring)
  have hPowIdentity_321 : S.finsuppStrictBound (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (h8Impl 3).le) (h8Impl 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have hPowIdentity_55 : S.finsuppStrictBound (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.2 (hm 1 2).le (by ring)
  have hPowIdentity_438 : S.finsuppStrictBound (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    powIdentity_589 S.finsuppStrictBound h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = coordinateWronskian D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have hTransLtIdentity : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [coordinateWronskian]; field_simp [hs.ne i, hs.ne j]; ring
  have hResidueField_2 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [coordinateWronskian]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have hPowDistinct_15 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [hPowIdentity_321]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have hELeL : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ hPowDistinct_15
  have clsInProof_11 : S.finsuppStrictBound (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = coordinateWronskian D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.finsuppStrictBound (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.finsuppStrictBound (L 1 3) * N ^ 2 = S.finsuppStrictBound (coordinateWronskian D a 1 3) := by
        rw [← hp, map_mul, map_mul, hallImpl, hallImpl, sq]
      rw [hq]; exact hplImpl 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.finsuppStrictBound e * N ^ 8 ≤ E := by rw [← hPowIdentity_321, ← map_mul, hELeL]; exact clsInProof_11
  have hPowEqTrans : ∀ i, S.finsuppStrictBound e * S.finsuppStrictBound (a i ^ 8) ≤ E := fun i => by rw [h8Impl]; exact hle
  have hPowIdentity_563 : ∀ i j, i ≠ j → S.finsuppStrictBound e * S.finsuppStrictBound (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have hNDistinct : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have hMaxEqBy_5 : S.finsuppStrictBound (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [hELeL, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := powStrictBound_55 S.finsuppStrictBound h2 (a 0) (a 1) (a 2) (a 3) (coordinateWronskian D a 1 3) (coordinateWronskian D a 2 3)
    (scaledDifferentialMinor D S.δ0 a 0) hN hE (hallImpl 0) (hallImpl 1) (hallImpl 2) (hallImpl 3) hs.eq (hplImpl 1 3) (hplImpl 2 3)
    (detFinThree_14 0).2 (hr3Impl 0)
  rw [← hL, ← hL] at c0
  have hMaxEqBy_13 : S.finsuppStrictBound (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    mulLtE_2 S.finsuppStrictBound hLeAntisymmIdentity_4 hPowIdentity_321 hNDistinct c0 hMaxEqBy_5
  have hMaxEqBy_15 : S.finsuppStrictBound (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 2 3 (by decide)) hMaxEqBy_13
    rwa [← hTransLtIdentity, add_comm] at this
  have c1 := powStrictBound_55 S.finsuppStrictBound h2 (a 1) (a 0) (a 3) (a 2) (coordinateWronskian D a 0 2) (coordinateWronskian D a 3 2)
    (scaledDifferentialMinor D S.δ0 (equivPermLam 1 a) 0) hN hE (hallImpl 1) (hallImpl 0) (hallImpl 3) (hallImpl 2)
    (by linear_combination (-1 : F) * hs.eq) (hplImpl 0 2) (hplImpl 3 2) (detFinThree_14 1).2 (hr3Impl 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have hMaxLeIdentity_2 : S.finsuppStrictBound (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    mulLtE_2 S.finsuppStrictBound hPowIdentity_921 (by rw [add_comm]; exact hLeAntisymmIdentity_4) hNDistinct c1 hMaxEqBy_15
  have hMaxEqBy_8 : S.finsuppStrictBound (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← hResidueField_2 1 3 2]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 3) hMaxEqBy_5 hMaxEqBy_15
  have hMaxEqBy_19 : S.finsuppStrictBound (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 1 2 (by decide)) hMaxEqBy_8
    rwa [← hTransLtIdentity, add_comm] at this
  have hSumIdentity_21 : S.finsuppStrictBound (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← hResidueField_2 0 2 3]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 2) hMaxLeIdentity_2 hMaxEqBy_13
  have hPowEqBy_30 : S.finsuppStrictBound (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← hResidueField_2 0 2 1]; exact lamGtLtE S.finsuppStrictBound h2 hE (hPowEqTrans 2) hMaxLeIdentity_2 hMaxEqBy_19
  have t10 : S.finsuppStrictBound (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 1 (by decide)) hPowEqBy_30
    rwa [← hTransLtIdentity, add_comm] at this
  have hTBound_5 : S.finsuppStrictBound (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 2 (by decide)) hMaxLeIdentity_2
    rwa [← hTransLtIdentity, add_comm] at this
  have hMaxEqBy_27 : S.finsuppStrictBound (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 0 3 (by decide)) hSumIdentity_21
    rwa [← hTransLtIdentity, add_comm] at this
  have hMaxEqBy_17 : S.finsuppStrictBound (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := mulLtE S.finsuppStrictBound h2 hE (hPowIdentity_563 1 3 (by decide)) hMaxEqBy_5
    rwa [← hTransLtIdentity, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.finsuppStrictBound (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have hOneLeMul_5 : E ≤ S.finsuppStrictBound e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, coordinateWronskian, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have hLamIdentity_4 : S.finsuppStrictBound (L q.1 q.2) < E := by
          have hidImpl : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [hidImpl]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : coordinateWronskian D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, hallImpl, hallImpl, ← sq]
        exact mul_lt_mul_of_pos_right hLamIdentity_4 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle hOneLeMul_5, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mulStrictBound_40 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem eIdentity_33 {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem addLtB_3 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem powIdentity_570 {F : Type} [Field F] (w : Valuation F Γ) (N maxWronskianRatio : Γ)
    (hN : 0 < N) (hep : 0 < maxWronskianRatio) (h2 : w 2 < 1)
    (c0 c1 c2 c3Impl hMulEqMulNonneg_44 hMulIdentity_33 hMulEqBy_93 IsNoetherianRingIsAlgebraicCondition valuationSubringInProof_4 MatrixIntermediateFieldCondition_4 m0 m1 prodEqMul maxLeMaxRightMap : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (hc2Impl : w c2 = N) (hc3 : w c3Impl = N)
    (hPowBound_125 : w hMulEqMulNonneg_44 ≤ maxWronskianRatio * N ^ 2) (hPowBound_103 : w hMulIdentity_33 ≤ maxWronskianRatio * N ^ 2) (hPowBound_129 : w hMulEqBy_93 ≤ maxWronskianRatio * N ^ 2)
    (hQ1Impl : w IsNoetherianRingIsAlgebraicCondition ≤ maxWronskianRatio * N ^ 2) (hQ2Impl : w valuationSubringInProof_4 ≤ maxWronskianRatio * N ^ 2) (hPowBound_80 : w MatrixIntermediateFieldCondition_4 ≤ maxWronskianRatio * N ^ 2)
    (regularOnAlgebraMap_2 : w hMulEqMulNonneg_44 < maxWronskianRatio * N ^ 2 → w hMulIdentity_33 < maxWronskianRatio * N ^ 2 → w hMulEqBy_93 < maxWronskianRatio * N ^ 2 →
      w IsNoetherianRingIsAlgebraicCondition < maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 < maxWronskianRatio * N ^ 2 → w MatrixIntermediateFieldCondition_4 < maxWronskianRatio * N ^ 2 → False)
    (hValuationSubringEqMul : c1 * valuationSubringInProof_4 - c2 * IsNoetherianRingIsAlgebraicCondition = c0 * hMulEqMulNonneg_44) (hMulIdentity_105 : c1 * MatrixIntermediateFieldCondition_4 - c3Impl * IsNoetherianRingIsAlgebraicCondition = c0 * hMulIdentity_33)
    (hValuationSubringEqMul_2 : c2 * MatrixIntermediateFieldCondition_4 - c3Impl * valuationSubringInProof_4 = c0 * hMulEqBy_93)
    (hm0 : w m0 ≤ maxWronskianRatio * N ^ 3) (hm1 : w m1 < maxWronskianRatio * N ^ 3) (hm2Impl : w prodEqMul < maxWronskianRatio * N ^ 3)
    (hMBound : w (maxLeMaxRightMap ^ 2 + c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) < maxWronskianRatio ^ 2 * N ^ 6)
    (detFinThree_20 : w (c0 * m0) < maxWronskianRatio * N ^ 4 → w (c1 * m1) < maxWronskianRatio * N ^ 4 → w (c2 * prodEqMul) < maxWronskianRatio * N ^ 4 →
      w (c3Impl * maxLeMaxRightMap) < maxWronskianRatio * N ^ 4)
    (hL1Impl : w (c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33) < N ^ 7 * (maxWronskianRatio * N ^ 2))
    (hL2 : w (c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93) < N ^ 7 * (maxWronskianRatio * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = maxWronskianRatio ∧
      w (hMulEqMulNonneg_44 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < maxWronskianRatio ∧
      w (hMulIdentity_33 / (c1 * c3Impl) - e * (c1 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio ∧
      w (hMulEqBy_93 / (c2 * c3Impl) - e * (c2 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio := by
  have inlInr : N ≠ 0 := ne_of_gt hN
  have hPowIdentity_927 : w hMulEqMulNonneg_44 = maxWronskianRatio * N ^ 2 ∨ w hMulIdentity_33 = maxWronskianRatio * N ^ 2 ∨ w hMulEqBy_93 = maxWronskianRatio * N ^ 2 ∨
      w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 ∨ w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 ∨ w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact regularOnAlgebraMap_2 (lt_of_le_of_ne hPowBound_125 hn.1) (lt_of_le_of_ne hPowBound_103 hn.2.1)
      (lt_of_le_of_ne hPowBound_129 hn.2.2.1) (lt_of_le_of_ne hQ1Impl hn.2.2.2.1)
      (lt_of_le_of_ne hQ2Impl hn.2.2.2.2.1) (lt_of_le_of_ne hPowBound_80 hn.2.2.2.2.2)
  have hE0 : 0 < maxWronskianRatio * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have heightLeFinrank : ∀ P : F, w P ≤ maxWronskianRatio * N ^ 2 → w (c0 * P) < N * (maxWronskianRatio * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mulStrictBound_40 hc0 hP hE0
  have e4 : N * (maxWronskianRatio * N ^ 3) = maxWronskianRatio * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hByIdentity_112 : w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) = maxWronskianRatio ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, hc2Impl, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hMulLeMulOfNonnegLeftIdentity_13 : maxWronskianRatio * N ^ 3 ≤ w maxLeMaxRightMap := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (maxLeMaxRightMap ^ 2) < maxWronskianRatio ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w maxLeMaxRightMap ^ 2 < (maxWronskianRatio * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = maxWronskianRatio ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4 = (maxLeMaxRightMap ^ 2 + c1 * c2 * IsNoetherianRingIsAlgebraicCondition * valuationSubringInProof_4) - maxLeMaxRightMap ^ 2 := by ring
      have hh := Valuation.map_sub_lt w hMBound hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, ← e4]
      exact mulStrictBound_40 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, hc1, ← e4]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * prodEqMul) < maxWronskianRatio * N ^ 4 := by
      rw [map_mul, hc2Impl, ← e4]; exact mul_lt_mul_of_pos_left hm2Impl hN
    have h3 := detFinThree_20 h0 h1 h2'
    rw [map_mul, hc3, ← e4] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left hMulLeMulOfNonnegLeftIdentity_13 zero_le))
  have hMaxEqBy_8 : w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr hValuationSubringEqMul hc1 hc2Impl (heightLeFinrank _ hPowBound_125)
  have hMaxEqBy_19 : w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 → w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hValuationSubringEqMul : c2 * IsNoetherianRingIsAlgebraicCondition - c1 * valuationSubringInProof_4 = -(c0 * hMulEqMulNonneg_44))
      hc2Impl hc1 (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_125)
  have hMaxEqBy_17 : w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 → w IsNoetherianRingIsAlgebraicCondition = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hMulIdentity_105 : c3Impl * IsNoetherianRingIsAlgebraicCondition - c1 * MatrixIntermediateFieldCondition_4 = -(c0 * hMulIdentity_33))
      hc3 hc1 (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_103)
  have hMaxEqBy_15 : w MatrixIntermediateFieldCondition_4 = maxWronskianRatio * N ^ 2 → w valuationSubringInProof_4 = maxWronskianRatio * N ^ 2 :=
    eIdentity_33 w inlInr (by linear_combination -hValuationSubringEqMul_2 : c3Impl * valuationSubringInProof_4 - c2 * MatrixIntermediateFieldCondition_4 = -(c0 * hMulEqBy_93))
      hc3 hc2Impl (by rw [Valuation.map_neg]; exact heightLeFinrank _ hPowBound_129)
  have extInProof_21 : N ^ 7 ≠ 0 := pow_ne_zero 7 inlInr
  have hPowIdentity_414 : w hMulEqMulNonneg_44 = maxWronskianRatio * N ^ 2 := by
    rcases hPowIdentity_927 with h | h | h | h | h | h
    · exact h
    · exact eIdentity_33 w extInProof_21 (x' := c3Impl ^ 7) (y' := -hMulIdentity_33)
        (by ring : c2 ^ 7 * hMulEqMulNonneg_44 - c3Impl ^ 7 * -hMulIdentity_33 = c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33)
        (by rw [map_pow, hc2Impl]) (by rw [map_pow, hc3]) hL1Impl (by rw [Valuation.map_neg, h])
    · exact eIdentity_33 w extInProof_21 (x' := c3Impl ^ 7) (y' := -hMulEqBy_93)
        (by ring : c1 ^ 7 * hMulEqMulNonneg_44 - c3Impl ^ 7 * -hMulEqBy_93 = c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (hByIdentity_112 h (hMaxEqBy_8 h)).elim
    · exact (hByIdentity_112 (hMaxEqBy_19 h) h).elim
    · exact (hByIdentity_112 (hMaxEqBy_17 h) (hMaxEqBy_15 h)).elim
  have submoduleInProof_311 : c1 ≠ 0 := fun h => inlInr (by rw [← hc1, h, map_zero])
  have submoduleInProof_335 : c2 ≠ 0 := fun h => inlInr (by rw [← hc2Impl, h, map_zero])
  have hInlInrDistinct_2 : c3Impl ≠ 0 := fun h => inlInr (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = hMulEqMulNonneg_44 / (c1 * c2 * c3Impl ^ 8) := ⟨_, rfl⟩
  have hP : hMulEqMulNonneg_44 = e * (c1 * c2 * c3Impl ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = maxWronskianRatio := by
    have hw : w e * (N ^ 8 * N ^ 2) = maxWronskianRatio * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, hc2Impl, hc3, hPowIdentity_414]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero inlInr inlInr) (pow_ne_zero 8 inlInr))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 inlInr) hw
  have hByIdentity_847 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) < maxWronskianRatio := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU hByIdentity_847
  have h2InProof_5 : w (2 * (e * c3Impl ^ 8)) < maxWronskianRatio := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (maxWronskianRatio * N ^ 2) → w (R / (c * c3Impl ^ 8)) < maxWronskianRatio := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (maxWronskianRatio * N ^ 2) := hR'
      _ = maxWronskianRatio * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show hMulEqMulNonneg_44 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + 2 * (e * c3Impl ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h2InProof_5
  · rw [show hMulIdentity_33 / (c1 * c3Impl) - e * (c1 ^ 8 + c3Impl ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + (c2 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulIdentity_33) / (c1 * c3Impl ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 hL1Impl)
  · rw [show hMulEqBy_93 / (c2 * c3Impl) - e * (c2 ^ 8 + c3Impl ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + c3Impl ^ 8)) + (c1 ^ 7 * hMulEqMulNonneg_44 + c3Impl ^ 7 * hMulEqBy_93) / (c2 * c3Impl ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc2Impl hL2)

theorem unfoldEqInProof_68 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a j i = -coordinateWronskian D a i j := by
  unfold coordinateWronskian; ring

theorem mulIdentity_1092 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * coordinateWronskian D a s k - a k * coordinateWronskian D a s j = a s * coordinateWronskian D a j k := by
  unfold coordinateWronskian; ring

theorem addEqZero_44 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * scaledDifferentialMinor D δ a 0 - a 1 * scaledDifferentialMinor D δ a 1 + a 2 * scaledDifferentialMinor D δ a 2 - a 3 * scaledDifferentialMinor D δ a 3 = 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem powEqZero_59 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * coordinateWronskian D a r 0 - a 1 ^ 7 * coordinateWronskian D a r 1 - a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h8Impl : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have hPowEqOnePow : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ hPowEqOnePow
    linear_combination h
  unfold coordinateWronskian
  linear_combination a r * h8Impl - D (a r) * heq

theorem powIdentity_1089 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 = scaledDifferentialMinor D δ a k ^ 2 := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem existsFinCases {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [equivPermLam, existsFrameFlat]

theorem existsFinCasesDone {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, equivPermLam k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨1, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨2, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)
    | (refine ⟨3, ?_⟩; simp [equivPermLam, existsFrameFlat]; done)

theorem unfoldLeAntisymmEq_42 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : maxCoordinateValuation w (equivPermLam k a) = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := existsFinCases a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := existsFinCasesDone a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (equivPermLam k a i)) (Finset.mem_univ j)

theorem bStrictBound_4 {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem powStrictBound_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < maxCoordinateValuation w a) (hep : 0 < maxWronskianRatio D w a) (hk : w (a k) = maxCoordinateValuation w a)
    (h : derivativeInProof_2 D w δ (equivPermLam k a) ≤ w 2 * maxWronskianRatio D w a ^ 2) :
    w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
      coordinateWronskian D (equivPermLam k a) 2 3) < maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := by
  have hb0Impl : equivPermLam k a 0 = a k := by fin_cases k <;> simp [equivPermLam, existsFrameFlat]
  have inlInr : maxCoordinateValuation w a ≠ 0 := hN.ne'
  unfold derivativeInProof_2 at h
  rw [unfoldLeAntisymmEq_42, if_pos (by rw [hb0Impl, hk])] at h
  unfold equivPerm_6 at h
  rw [map_div₀, map_pow, hb0Impl, hk] at h
  have e7Impl : maxCoordinateValuation w a * maxCoordinateValuation w a ^ 6 = maxCoordinateValuation w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
          coordinateWronskian D (equivPermLam k a) 2 3) / maxCoordinateValuation w a ^ 7 * maxCoordinateValuation w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 inlInr)).symm
    _ = maxCoordinateValuation w a * (w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 *
          coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) / maxCoordinateValuation w a ^ 7) * maxCoordinateValuation w a ^ 6 := by
        rw [← e7Impl]; ac_rfl
    _ ≤ w 2 * maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < maxWronskianRatio D w a ^ 2 * maxCoordinateValuation w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem powStrictBound_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N maxWronskianRatio : Γ) (hN : 0 < N) (hep : 0 < maxWronskianRatio) (hle : ∀ i, w (a i) ≤ N)
    (hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio * N ^ 2)
    (hnuImpl : w (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 *
      coordinateWronskian D (equivPermLam k a) 2 3) < maxWronskianRatio ^ 2 * N ^ 6)
    (hsmImpl : w (equivPermLam k a 1) < N ∨ w (equivPermLam k a 2) < N) : w (scaledDifferentialMinor D δ a k) < maxWronskianRatio * N ^ 3 := by
  have hb : ∀ i, w (equivPermLam k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := existsFinCases a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (coordinateWronskian D (equivPermLam k a) i j) ≤ maxWronskianRatio * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := existsFinCases a k i
    obtain ⟨j', hj⟩ := existsFinCases a k j
    unfold coordinateWronskian; rw [hi, hj]; exact hplImpl i' j'
  have hE : 0 < maxWronskianRatio * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (equivPermLam k a 1 * equivPermLam k a 2) < N * N := by
    rw [map_mul]
    rcases hsmImpl with h | h
    · exact mulStrictBound_40 h (hb 2) hN
    · rw [mul_comm (w _)]; exact mulStrictBound_40 h (hb 1) hN
  have hT : w (equivPermLam k a 1 * equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) <
      maxWronskianRatio ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (maxWronskianRatio * N ^ 2) * (maxWronskianRatio * N ^ 2) :=
          mulStrictBound_40 (mulStrictBound_40 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = maxWronskianRatio ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (scaledDifferentialMinor D δ a k ^ 2) < maxWronskianRatio ^ 2 * N ^ 6 := by
    rw [← powIdentity_1089 D δ a k,
      show scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 = (scaledDifferentialMinor D δ (equivPermLam k a) 0 ^ 2 + equivPermLam k a 1 * equivPermLam k a 2 *
        coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3) - equivPermLam k a 1 * equivPermLam k a 2 *
        coordinateWronskian D (equivPermLam k a) 1 3 * coordinateWronskian D (equivPermLam k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ hnuImpl hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem powStrictBound_111 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N maxWronskianRatio : Γ) (hN : 0 < N)
    (hep : 0 < maxWronskianRatio) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (hplImpl : ∀ i j, w (coordinateWronskian D a i j) ≤ maxWronskianRatio * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3 - a s ^ 7 * coordinateWronskian D a r s) : w X < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
  have hE : 0 < N ^ 7 * (maxWronskianRatio * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have htermImpl : ∀ l, w (a l ^ 7 * coordinateWronskian D a r l) ≤ N ^ 7 * (maxWronskianRatio * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (hplImpl r l)
  have hsum : w (a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
      a 3 ^ 7 * coordinateWronskian D a r 3) < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
    rw [show a 0 ^ 7 * coordinateWronskian D a r 0 + a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2 +
        a 3 ^ 7 * coordinateWronskian D a r 3 = 2 * (a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2) by
        linear_combination powEqZero_59 D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * coordinateWronskian D a r 1 + a 2 ^ 7 * coordinateWronskian D a r 2) ≤
          w 2 * (N ^ 7 * (maxWronskianRatio * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (htermImpl 1) (htermImpl 2)) zero_le
      _ < N ^ 7 * (maxWronskianRatio * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have finsuppSingle_53 : w (a s ^ 7 * coordinateWronskian D a r s) < N ^ 7 * (maxWronskianRatio * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mulStrictBound_40 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (hplImpl r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum finsuppSingle_53

theorem powStrictBound_132 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have h8Impl : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h8Impl 1) (h8Impl 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem powIdentity_1066 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N maxWronskianRatio : Γ) (hep : 0 < maxWronskianRatio)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = maxWronskianRatio) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (coordinateWronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < maxWronskianRatio) := by
  have hKBound_2 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [hKBound_2]; exact hU), hKBound_2]
  have h2InProof_5 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < maxWronskianRatio := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show coordinateWronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [unfoldEqInProof_68]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem powIdentity_514 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) :
    ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.finsuppStrictBound x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, hsmImpl⟩ := hk
  have htop : ∀ i, i ≠ s → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i hi => by
    have h := pairInProof_27 i s hi
    rcases le_total (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt hsmImpl)
    · rwa [max_eq_left h'] at h
  have hBallIdentity_2 : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    unfold maxWronskianRatio
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [hBallIdentity_2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE0 : 0 < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.atTopAlgebraMap 0 1 (by decide))) (hplImpl 0 1)
  have hep : 0 < maxWronskianRatio D S.finsuppStrictBound a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at hE0
    exact lt_irrefl _ hE0
  have regularOnAlgebraMap_2 : (∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
    have h' := h q.1 q.2
    rw [hBallIdentity_2, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    unfold scaledMinorValuationRatio at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have hEquivPermEqPow := fun k hk => powStrictBound_102 D S.finsuppStrictBound S.δ0 a k h2 hN hep hk (hnuImpl k)
  fin_cases s
  · have hs0 : S.finsuppStrictBound (a 0) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (coordinateWronskian D a 1 2)
      (coordinateWronskian D a 1 3) (coordinateWronskian D a 2 3) (coordinateWronskian D a 0 1) (coordinateWronskian D a 0 2)
      (coordinateWronskian D a 0 3) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 2)
      (scaledDifferentialMinor D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [unfoldEqInProof_68, Valuation.map_neg]; assumption)
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 0 1 2)
      (mulIdentity_1092 D a 0 1 3)
      (mulIdentity_1092 D a 0 2 3) (hmi 0)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 1 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 1 (htop 1 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 2 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 2 (htop 2 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 3 (htop 3 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        try ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 1 0 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 2 0 hs0
          (a 3 ^ 7 * coordinateWronskian D a 2 3 - a 1 ^ 7 * coordinateWronskian D a 1 2) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 1) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (coordinateWronskian D a 0 3)
      (coordinateWronskian D a 0 2) (coordinateWronskian D a 3 2) (coordinateWronskian D a 1 0) (coordinateWronskian D a 1 3)
      (coordinateWronskian D a 1 2) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 3)
      (scaledDifferentialMinor D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [unfoldEqInProof_68, Valuation.map_neg]; assumption)
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 1 0 3)
      (mulIdentity_1092 D a 1 0 2)
      (mulIdentity_1092 D a 1 3 2) (hmi 1)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 0 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 0 (htop 0 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 3 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 3 (htop 3 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 2 (htop 2 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        try ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 0 1 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 3 1 hs0
          (a 2 ^ 7 * coordinateWronskian D a 3 2 - a 0 ^ 7 * coordinateWronskian D a 0 3) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 2) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (coordinateWronskian D a 0 3)
      (coordinateWronskian D a 0 1) (coordinateWronskian D a 3 1) (coordinateWronskian D a 2 0) (coordinateWronskian D a 2 3)
      (coordinateWronskian D a 2 1) (scaledDifferentialMinor D S.δ0 a 2) (scaledDifferentialMinor D S.δ0 a 0) (scaledDifferentialMinor D S.δ0 a 3)
      (scaledDifferentialMinor D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [unfoldEqInProof_68, Valuation.map_neg]; assumption)
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 2 0 3)
      (mulIdentity_1092 D a 2 0 1)
      (mulIdentity_1092 D a 2 3 1) (hmi 2)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 0 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 0 (htop 0 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 3 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 3 (htop 3 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 1 (htop 1 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        try ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 0 2 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 3 2 hs0
          (a 1 ^ 7 * coordinateWronskian D a 3 1 - a 0 ^ 7 * coordinateWronskian D a 0 3) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2
  · have hs0 : S.finsuppStrictBound (a 3) < maxCoordinateValuation S.finsuppStrictBound a := hsmImpl
    obtain ⟨e, hwe, hScEqLeTrans_2, hPowEqBy_139, hPowIdentity_990⟩ := powIdentity_570 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a)
      (maxWronskianRatio D S.finsuppStrictBound a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (coordinateWronskian D a 1 2)
      (coordinateWronskian D a 1 0) (coordinateWronskian D a 2 0) (coordinateWronskian D a 3 1) (coordinateWronskian D a 3 2)
      (coordinateWronskian D a 3 0) (scaledDifferentialMinor D S.δ0 a 3) (scaledDifferentialMinor D S.δ0 a 1) (scaledDifferentialMinor D S.δ0 a 2)
      (scaledDifferentialMinor D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _) (hplImpl _ _)
      (fun h12 h13 h23 hq1Impl hq2Impl hq3 => regularOnAlgebraMap_2 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [unfoldEqInProof_68, Valuation.map_neg]; assumption)
          | (simp [coordinateWronskian]; exact hE0))
      (mulIdentity_1092 D a 3 1 2)
      (mulIdentity_1092 D a 3 1 0)
      (mulIdentity_1092 D a 3 2 0) (hmi 3)
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 1 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 1 (htop 1 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (powStrictBound_72 D S.finsuppStrictBound S.δ0 a 2 _ _ hN hep hle hplImpl
        (hEquivPermEqPow 2 (htop 2 (by decide))) (by simp [equivPermLam, existsFrameFlat, hs0]))
      (by
        have h := hEquivPermEqPow 0 (htop 0 (by decide))
        rw [powIdentity_1089] at h
        convert h using 3
        simp [equivPermLam, existsFrameFlat, coordinateWronskian]
        try ring)
      (fun h0 h1 h2' => bStrictBound_4 S.finsuppStrictBound (fun k => a k * scaledDifferentialMinor D S.δ0 a k) _
        (addEqZero_44 D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 1 3 hs0 _
        (by unfold coordinateWronskian; ring))
      (by
        have h := powStrictBound_111 D S.finsuppStrictBound a _ _ hN hep h2 hle hplImpl hs.eq 2 3 hs0
          (a 0 ^ 7 * coordinateWronskian D a 2 0 - a 1 ^ 7 * coordinateWronskian D a 1 2) (by unfold coordinateWronskian; ring)
        rw [add_comm]
        refine addLtB_3 S.finsuppStrictBound h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (hplImpl _ _))
      (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have hAddEqValuation_2 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hScEqLeTrans_2
    have hAddEqValuation_5 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hPowEqBy_139
    have hAddEqValuation_4 := powIdentity_1066 D S.finsuppStrictBound a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (powStrictBound_132 S.finsuppStrictBound a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) hPowIdentity_990
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact hAddEqValuation_2.1
      | exact hAddEqValuation_2.2
      | exact hAddEqValuation_5.1
      | exact hAddEqValuation_5.2
      | exact hAddEqValuation_4.1
      | exact hAddEqValuation_4.2

theorem withZeroCoeLtCoeLt_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem ltTrichotomyAbsurdLt_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (logLeNatAbs (S.finsuppStrictBound g)) (logLeNatAbs (S.finsuppStrictBound h)) with hl | hl | hl
  · exact hl
  · exact absurd (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) (ne_of_lt hgh)
  · exact absurd (withZeroCoeLtCoeLt_3 listHeightLog hg0 hl) (not_lt_of_gt hgh)

theorem subEqZeroMapZeroEq_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g g' : F} (h : S.finsuppStrictBound (g' - g) < S.finsuppStrictBound g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := ltTrichotomyAbsurdLt_5 S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    withZeroCoeLtCoeLt_3 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem mapZeroNotLtZeroLt_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact withZeroCoeLtCoeLt_3 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact ltTrichotomyAbsurdLt_5 S hg hh hgh)

theorem oneStrictBound_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := mapZeroNotLtZeroLt_2 S hs d
  rwa [map_one] at this


theorem powEqMul_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (coordinateWronskian D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (subEqZeroMapZeroEq_2 S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem algebraMapBound_50 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤ X ^ 2 ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (pderivInProof_11 K F D (S.w d) (S.δ d) a _ (oneStrictBound_41 S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem primrecSuccIdentity_101 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' ∧ logLeNatAbs (γ * γ') = logLeNatAbs γ + logLeNatAbs γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem xBound_35 {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs X)
    (subgroupZMod_3 : primrecSucc X = 0) (h0 : 0 ≤ primrecSucc γ) : γ ≤ X :=
  (valuationIffComap h hX hl).mpr (by omega)

theorem oneIdentity_272 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem univIdentity_73 {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem mapMulOneMulEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    maxCoordinateValuation w b = maxCoordinateValuation w a ∧ maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hvImpl : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : maxCoordinateValuation w b = maxCoordinateValuation w a := univIdentity_73 _ _ σ hvImpl
  refine ⟨hN, ?_⟩
  unfold maxWronskianRatio
  rw [hN, univIdentity_73 (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem algebraMapIdentity_363 {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, subMemSubmodule a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem algebraMapIdentity_603 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D w a := by
  obtain ⟨σ, c, hc, hb⟩ := algebraMapIdentity_363 a z q
  have hu : w (algebraMap K F z) = 1 :=
    oneIdentity_272 w (by rw [← map_pow, hz, map_neg, map_one])
  refine mapMulOneMulEq_8 D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem powBoundInProof_1145 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
  have hi : S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  have hj : S.finsuppStrictBound (a j) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem smallZeroLtIffEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hy : S.finsuppStrictBound y = maxCoordinateValuation S.finsuppStrictBound a ^ 8) (hc : S.finsuppStrictBound c ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine subEqZeroMapZeroEq_2 S ?_ d
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.finsuppStrictBound 2 * S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl hc
    _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem powIdentity_687 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 0 1) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 2 2)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 1))
      (by linear_combination heq) d

theorem powIdentity_1201 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 0 2) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 1)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 2))
      (by linear_combination heq) d

theorem powIdentity_791 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact smallZeroLtIffEq S a _ _ _ hN hy (powBoundInProof_1145 S a 1 2) (by ring) d
  · exact smallZeroLtIffEq S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (powBoundInProof_1145 S a 1 2)
      (by linear_combination heq) d

theorem powIdentity_523 {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 SubmoduleFinrankCondition U1Impl U2Impl submonoidInProof_8 : F) (h1 : w (e * U1Impl) = w L1) (h2 : w (e * U2Impl) = w L2)
    (h3 : w (e * submonoidInProof_8) = w SubmoduleFinrankCondition) (extInProof : w U1Impl = w P ^ 2) (hU2Impl : w U2Impl = w R ^ 2)
    (hNormLeExp : w submonoidInProof_8 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w SubmoduleFinrankCondition ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w SubmoduleFinrankCondition := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, extInProof, hU2Impl, hNormLeExp, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem powBoundInProof_1313 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (X : Γ)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (existsDenCast : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (hk : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a) (hl : S.finsuppStrictBound (a l) = maxCoordinateValuation S.finsuppStrictBound a)
    (hm : S.finsuppStrictBound (a m) = maxCoordinateValuation S.finsuppStrictBound a) (hn : S.finsuppStrictBound (a n) = maxCoordinateValuation S.finsuppStrictBound a)
    (hG : S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
      S.w d (coordinateWronskian D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
      S.w d (coordinateWronskian D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := powIdentity_523 (S.w d) e _ _ _ _ _ _ _ _ _
    (powEqMul_120 S a e he i j hIDistinct_2 hi hj d)
    (powEqMul_120 S a e he k l hKDistinct hk hl d)
    (powEqMul_120 S a e he m n hMDistinct_3 hm hn d)
    (powIdentity_687 S a heq hN h1.1 i j hij d)
    (powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d)
    (powIdentity_791 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem maxChoiceInlEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (pairInProof_27 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = maxCoordinateValuation w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = maxCoordinateValuation w a ∧ w (a j) = maxCoordinateValuation w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [pairInProof_27 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have hPowEqBy_30 := t 0 1 (by decide)
  have hMaxLeIdentity_2 := t 0 2 (by decide)
  have hSumIdentity_21 := t 0 3 (by decide)
  have hMaxEqBy_8 := t 1 2 (by decide)
  have hMaxEqBy_5 := t 1 3 (by decide)
  have hMaxEqBy_13 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = maxCoordinateValuation w a
    · by_cases h1 : w (a 1) = maxCoordinateValuation w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hMaxEqBy_8.resolve_left h1, hMaxEqBy_5.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, hMaxLeIdentity_2.resolve_left h0, hSumIdentity_21.resolve_left h0⟩
  · by_cases h0 : w (a 0) = maxCoordinateValuation w a
    · by_cases h2 : w (a 2) = maxCoordinateValuation w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hMaxEqBy_8.resolve_right h2, hMaxEqBy_13.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, hPowEqBy_30.resolve_left h0, hSumIdentity_21.resolve_left h0⟩
  · by_cases h1 : w (a 1) = maxCoordinateValuation w a
    · by_cases h2 : w (a 2) = maxCoordinateValuation w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hMaxLeIdentity_2.resolve_right h2, hMaxEqBy_13.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, hPowEqBy_30.resolve_right h1, hMaxEqBy_5.resolve_left h1⟩

namespace LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem powBoundInProof_1185 {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (coprimeCard : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (hZImpl : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at hZImpl
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := hZImpl
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' coprimeCard le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem existsExistsMemEqSupUniv_11 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, maxCoordinateValuation w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem valueNeZero_624 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem ltOfLeOfLtValuationEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (hvImpl : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra hNeInProof
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hvImpl hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem inlInrIdentity_17 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (inlInr_2 : Γ)
    (hmax : max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = inlInr_2) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.finsuppStrictBound (a c) = inlInr_2 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with h | h | h
  · have hd := mapZeroNotLtZeroLt_2 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.finsuppStrictBound (a i) = inlInr_2 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := mapZeroNotLtZeroLt_2 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem leAntisymmLeSupEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = maxCoordinateValuation (S.w d) a) : S.finsuppStrictBound (a t) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_11 S.finsuppStrictBound a
  refine le_antisymm (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := mapZeroNotLtZeroLt_2 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem powIdentity_1128 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.finsuppStrictBound (a 1) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 1)
  have hc : S.finsuppStrictBound (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact smallZeroLtIffEq S a _ _ _ hN hy hc (by ring) d

theorem powStrictBound_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.finsuppStrictBound (a c) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ c)
  have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.finsuppStrictBound (4 * a c ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * S.finsuppStrictBound (a c) ^ 8 ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := mapZeroNotLtZeroLt_2 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem powBoundInProof_1153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : maxCoordinateValuation w a ≠ 0) (isIntegralAdjoin_72 : maxCoordinateValuation w b = maxCoordinateValuation w a) (hEqInProof_66 : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hbe : w (eighthPowerDifference b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * maxCoordinateValuation w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (coordinateWronskian D a i j / (a i * a j)) = w e * maxCoordinateValuation w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (hZImpl : weightedWronskianRatio D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have coprimeCard : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := by
    have h0 : w (a 0) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (coordinateWronskian D a i j) = w e * maxCoordinateValuation w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * maxCoordinateValuation w a ^ 8 * max (w (b 0)) (w (b 1)) * maxCoordinateValuation w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / maxCoordinateValuation w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold weightedWronskianRatio eighthPowerGapRatio firstPairValuationRatio at hZImpl
  rw [hEqInProof_66, isIntegralAdjoin_72, hbe] at hZImpl
  have h := powBoundInProof_1185 hN hm0 hp coprimeCard hε hq' hZImpl
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem powBoundInProof_1643 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨isIntegralAdjoin_72, hEqInProof_66⟩ := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  have hN := valueNeZero_624 (S.w d) a (hs.ne 0)
  have inlInr := valueNeZero_624 S.finsuppStrictBound a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 inlInr h'.symm
  have hpos : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  have hem : max (S.w d (subMemSubmodule a (algebraMap K F z) (0, s) 0))
      (S.w d (subMemSubmodule a (algebraMap K F z) (0, s) 1)) < maxCoordinateValuation (S.w d) a := by
    unfold firstPairValuationRatio at hc
    rw [isIntegralAdjoin_72, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have hAddLeArithmetic := powIdentity_1128 S a inlInr h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ maxCoordinateValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := existsExistsMemEqSupUniv_11 (S.w d) a
  have hPowLeT_2 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : subMemSubmodule a (algebraMap K F z) (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    rw [hb] at hem hpos isIntegralAdjoin_72 hEqInProof_66
    have hx : S.w d (a 0) < maxCoordinateValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < maxCoordinateValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 1) = maxCoordinateValuation (S.w d) a ∨
        S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
      rcases hPowLeT_2 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := ltOfLeOfLtValuationEq_2 (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have h2InProof_4 := leAntisymmLeSupEq_3 S a 2 d h2
    obtain ⟨c, hSubNeSubNeZero_9, hc0, hcd⟩ := inlInrIdentity_17                     S a 0 1 _ (pairInProof_27 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have hc2Impl : c ≠ 2 := by rcases hSubNeSubNeZero_9 with rfl | rfl <;> decide
    have hL : S.w d (coordinateWronskian D a c 2 / (a c * a 2)) = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 := by
      rw [← powEqMul_120 S a e he c 2 hc2Impl hc0 h2InProof_4 d,          map_mul]
      rcases hSubNeSubNeZero_9 with rfl | rfl
      · rw [powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [powIdentity_791 S a hs.eq inlInr h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine powBoundInProof_1153 D (S.w d) a a e X c 2 hN                      isIntegralAdjoin_72 hEqInProof_66 hAddLeArithmetic
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact powStrictBound_100 S a inlInr                  h1.1 c d) hpos
  · have hb : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hb0Impl : existsFrameFlat a 0 = a 2 := rfl
    have hb1 : existsFrameFlat a 1 = a 3 := rfl
    rw [hb] at hem hpos isIntegralAdjoin_72 hEqInProof_66
    rw [hb0Impl, hb1] at hem
    have hx : S.w d (a 2) < maxCoordinateValuation (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < maxCoordinateValuation (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a ∨
        S.w d (a 0) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 1) = maxCoordinateValuation (S.w d) a := by
      rcases hPowLeT_2 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h1Impl⟩ := ltOfLeOfLtValuationEq_2 (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have rangeCondition_9 := leAntisymmLeSupEq_3 S a 0 d h0
    obtain ⟨c, hSubNeSubNeZero_9, hc0, hcd⟩ := inlInrIdentity_17 S a 2                      3 _ (pairInProof_27 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h1Impl]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h1Impl]
    have hc2Impl : (0 : Fin 4) ≠ c := by rcases hSubNeSubNeZero_9 with rfl | rfl <;> decide
    have hL : S.w d (coordinateWronskian D a 0 c / (a 0 * a c)) = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 := by
      rw [← powEqMul_120 S a e he 0 c hc2Impl rangeCondition_9 hc0 d, map_mul]
      rcases hSubNeSubNeZero_9 with rfl | rfl
      · rw [powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [powIdentity_791 S a hs.eq inlInr h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : eighthPowerDifference (existsFrameFlat a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold eighthPowerDifference
      rw [hb0Impl, hb1]
      linear_combination (-1 : F) * hs.eq
    refine powBoundInProof_1153 D (S.w d) a (existsFrameFlat a) e X 0                        c hN isIntegralAdjoin_72 hEqInProof_66
      (by rw [hbe]; exact hAddLeArithmetic)
      (by rw [hb0Impl]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [hb0Impl, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [hb0Impl, hb1, ← hcd]; exact powStrictBound_100 S a                   inlInr h1.1 c d) hpos

theorem powBoundInProof_1278 (ε N m r p q maxWronskianRatio powBoundSubmodule submoduleInProof_20 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ maxWronskianRatio * N ^ 2) (hnb : powBoundSubmodule * N ^ 8 = r ^ 2)
    (h4 : submoduleInProof_20 * m ^ 8 ≤ r ^ 2)
    (hZImpl : maxWronskianRatio ^ 4 * powBoundSubmodule ^ 2 / ((m / N) ^ 4 * max powBoundSubmodule (submoduleInProof_20 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (hr4 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hNbNonneg : powBoundSubmodule ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have hmxImpl : max powBoundSubmodule (submoduleInProof_20 * (m / N) ^ 8) = powBoundSubmodule := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hNDistinct, hnb]
    exact h4
  rw [hmxImpl] at hZImpl
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have valuationEp : ε * N ^ 8 * (m / N) ≤ maxWronskianRatio := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ maxWronskianRatio * N ^ 2 := hep
  generalize m / N = t at hZImpl valuationEp ht
  have hden : (0 : Γ) < t ^ 4 * powBoundSubmodule := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) hNbNonneg)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * powBoundSubmodule)
        = ε ^ 4 * N ^ 24 * t ^ 4 * powBoundSubmodule * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * powBoundSubmodule ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ maxWronskianRatio ^ 4 * powBoundSubmodule ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le valuationEp 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl hr4)) hq

theorem iNeMax {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (existsDenCast : k ≠ l)
    (huv : u ≠ v) (hallImpl : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < maxCoordinateValuation (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a ∧
      S.w d (a j) = maxCoordinateValuation (S.w d) a ∧ S.w d (a i) < maxCoordinateValuation (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ maxCoordinateValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hle0 : ∀ t, S.finsuppStrictBound (a t) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun t =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have h8Impl : ∀ t, S.w d (a t) < maxCoordinateValuation (S.w d) a → S.w d (a t ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h8Impl k hk) (h8Impl l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 →
      S.w d (a x) = maxCoordinateValuation (S.w d) a → S.w d (a y) = maxCoordinateValuation (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := h8Impl y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : maxCoordinateValuation (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = maxCoordinateValuation (S.w d) a ∧ S.w d (a v) = maxCoordinateValuation (S.w d) a := by
    rcases hallImpl t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.finsuppStrictBound (a x) < maxCoordinateValuation S.finsuppStrictBound a := lt_of_le_of_ne (hle0 x) hx
    have hy : S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a := by
      rcases max_choice (S.finsuppStrictBound (a x)) (S.finsuppStrictBound (a y)) with e | e <;> rw [pairInProof_27 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S
      (show S.finsuppStrictBound (a x) < S.finsuppStrictBound (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, hjuImpl, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a := by
    rcases max_choice (S.finsuppStrictBound (a u)) (S.finsuppStrictBound (a v)) with e | e <;> rw [pairInProof_27 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have hjd : S.w d (a j) = maxCoordinateValuation (S.w d) a := by
    rcases hjuImpl with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm existsDenCast) h, hj0, hjd, hl, max_eq_right h⟩
    rcases hjuImpl with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l existsDenCast h, hj0, hjd, hk, max_eq_left h⟩
    rcases hjuImpl with rfl | rfl
    exacts [hku, hkv]

theorem powIdentity_1037 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact smallZeroLtIffEq S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (powBoundInProof_1145 S a 0 2) (powBoundInProof_1145 S a 2 2))
    (by ring) d

theorem powBoundInProof_1551 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (e : F)
    (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (i j : Fin 4) (hij : i ≠ j) (hi0Impl : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) (hj0 : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) (hjd : S.w d (a j) = maxCoordinateValuation (S.w d) a) (hidImpl : S.w d (a i) < maxCoordinateValuation (S.w d) a) :
    S.w d e * maxCoordinateValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordinateValuation (S.w d) a ≤
      maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
  have hl := powEqMul_120 S a e he i j hij hi0Impl hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, hjd]
    rw [map_pow, map_pow, hjd]
    exact pow_lt_pow_left₀ hidImpl zero_le (by norm_num)
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hjd]; simpa using hNeInProof j
  have hplImpl : S.w d (coordinateWronskian D a i j) =
      S.w d e * maxCoordinateValuation (S.w d) a ^ 8 * S.w d (a i) * maxCoordinateValuation (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (hNeInProof i) (hNeInProof j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (coordinateWronskian D a i j) hm, map_mul, ← hl, map_mul, hjd]
    simp only [mul_assoc]
  rw [← hplImpl]
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem powBoundInProof_1377 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  obtain ⟨hMulIdentityEqSqrt, hEb⟩ := algebraMapIdentity_603 D (S.w d) a z hz (1, s)
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0)))
      (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ maxCoordinateValuation (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 0))) (hle 0)).ne'
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact inlInr ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 0))
      (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 1)) < maxCoordinateValuation (S.w d) a := by
    have h' := hc
    unfold firstPairValuationRatio at h'
    rwa [hMulIdentityEqSqrt, div_lt_one₀ (zero_lt_iff.mpr hNdImpl)] at h'
  obtain ⟨i, j, hij, hi0Impl, hj0, hjd, hidImpl, hmxImpl, hbe⟩ : ∃ i j, i ≠ j ∧
      S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a ∧ S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a ∧
      S.w d (a j) = maxCoordinateValuation (S.w d) a ∧ S.w d (a i) < maxCoordinateValuation (S.w d) a ∧
      max (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 0))
        (S.w d (subMemSubmodule a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : subMemSubmodule a (algebraMap K F z) (1, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (1, false) 1 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have evalIdentity : eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [eighthPowerDifference, subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [e0, e1] at hc' ⊢
      rw [evalIdentity, powIdentity_1037 S a inlInr h1.2.1 d]
      obtain ⟨i, j, h⟩ := iNeMax S a pairInProof_27 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : subMemSubmodule a (algebraMap K F z) (1, true) 0 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (1, true) 1 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have evalIdentity : eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [eighthPowerDifference, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [evalIdentity, powIdentity_1037 S a inlInr h1.2.1 d]
      obtain ⟨i, j, h⟩ := iNeMax S a pairInProof_27 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have hZp : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)) hZImpl
  unfold weightedWronskianRatio firstPairValuationRatio at hZp
  rw [hEb, hMulIdentityEqSqrt, hmxImpl] at hZp
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) * maxCoordinateValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold eighthPowerGapRatio
    rw [hMulIdentityEqSqrt, div_mul_cancel₀ _ (pow_ne_zero _ hNdImpl), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h4Impl : S.finsuppStrictBound (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.finsuppStrictBound (4 * a i ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, hi0Impl, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h4Impl
    have h' := mapZeroNotLtZeroLt_2 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have hLogIdentity_13 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr hR0Impl
  have polynomialPadicAlgCl_2 := powBoundInProof_1278 (S.w d e) (maxCoordinateValuation (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (maxWronskianRatio D (S.w d) a) (eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s))) (S.w d 4) X hNdImpl hm0 hr0
    (powBoundInProof_1551 S a hNeInProof e he i j hij hi0Impl hj0 d hjd hidImpl) hnb h4 hZp
    (hLogIdentity_13 0 1) (hLogIdentity_13 1 2) (hLogIdentity_13 0 2)
  simp only [map_mul, map_pow]
  exact polynomialPadicAlgCl_2

theorem ltOfLeOfLtValuationEq {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (hvImpl : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra hNeInProof
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hvImpl hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem powIdentity_1102 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem maxIdentity_238 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.finsuppStrictBound (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.finsuppStrictBound (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.finsuppStrictBound (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have aMemB : S.finsuppStrictBound (a i) = N ∨ S.finsuppStrictBound (a j) = N := by
    rcases max_choice (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.finsuppStrictBound (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := aMemB.resolve_left hx
      have hlt : S.finsuppStrictBound (a i) < S.finsuppStrictBound (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S hlt d))
  · by_cases hy : S.finsuppStrictBound (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := aMemB.resolve_right hy
      have hlt : S.finsuppStrictBound (a j) < S.finsuppStrictBound (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (mapZeroNotLtZeroLt_2 S hlt d))

theorem powBoundInProof_1515 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0) (X : Γ)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < maxCoordinateValuation (S.w d) a)
    (hpos : maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / maxCoordinateValuation (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / maxCoordinateValuation (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0))
      (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))).ne'
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have hPowEqLeCeil_4 : ∀ i, S.w d (a i) ≤ maxCoordinateValuation (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hc2Impl : S.w d (a c2) < maxCoordinateValuation (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, hi0Impl⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have hMvPolynomialIdentity_9 : maxCoordinateValuation (S.w d) a = S.w d (a i0) := hi0Impl
  have hallImpl : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = maxCoordinateValuation (S.w d) a ∨ S.w d (a t2) = maxCoordinateValuation (S.w d) a := by
    rcases hallImpl i0 with h | h | h | h <;> subst h
    · exact absurd hMvPolynomialIdentity_9.symm (ne_of_lt hc1)
    · exact absurd hMvPolynomialIdentity_9.symm (ne_of_lt hc2Impl)
    · exact Or.inl hMvPolynomialIdentity_9.symm
    · exact Or.inr hMvPolynomialIdentity_9.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨ht1Impl, ht2Impl⟩ := ltOfLeOfLtValuationEq (S.w d) _ _ _ _ _ heq' hc1 hc2Impl (hPowEqLeCeil_4 t1)
    (hPowEqLeCeil_4 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(powIdentity_1102 _ _ _ _ hc1 ht1Impl).1,
        (powIdentity_1102 _ _ _ _ hc1 ht2Impl).1⟩
    · exact ⟨(powIdentity_1102 _ _ _ _ hc2Impl ht1Impl).2,
        (powIdentity_1102 _ _ _ _ hc1 ht1Impl).2⟩
  have hMaxEqLeMaxRight_4 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have hAddIdentity_156 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, hcmImpl, hc0, hcd⟩ := maxIdentity_238 S a c1 c2 _ (pairInProof_27 c1 c2 hMaxEqLeMaxRight_4) d
  obtain ⟨t, htm, ht0Impl, -⟩ := maxIdentity_238 S a t1 t2 _ (pairInProof_27 t1 t2 hAddIdentity_156) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases hcmImpl with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = maxCoordinateValuation (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with hMdefImpl
  set argInProof_2 := maxCoordinateValuation (S.w d) a with argInProof_24
  have hM : M ≠ 0 := by rw [← hcd]; simpa using hNeInProof c
  have hArgIdentity_8 : S.w d (a c) < argInProof_2 := by rw [hcd]; exact hc
  have h8Impl : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ hArgIdentity_8 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = argInProof_2 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ h8Impl, map_pow, htd]
  have hl := powEqMul_120 S a e he c t hct hc0 ht0Impl d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have hplImpl : S.w d (coordinateWronskian D a c t) = S.w d e * argInProof_2 ^ 8 * (M * argInProof_2) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM hNdImpl)]
  have hep : S.w d e * argInProof_2 ^ 7 * M ≤ maxWronskianRatio D (S.w d) a := by
    have h' : S.w d e * argInProof_2 ^ 7 * M = S.w d (coordinateWronskian D a c t) / argInProof_2 ^ 2 := by
      rw [hplImpl]; field_simp
    rw [h']
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := powIdentity_791 S a heq inlInr hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hQne : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 inlInr hQ.symm
  have hNatDegreeLeN_2 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using hQne
  have h4 : S.finsuppStrictBound (4 : F) < 1 := by
    have h2 : S.finsuppStrictBound (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have hcen : S.finsuppStrictBound (4 * a c ^ 8) < S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h4
  have hdir := mapZeroNotLtZeroLt_2 S hcen d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / argInProof_2 ^ 8) (S.w d 4 * (M / argInProof_2) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / argInProof_2 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have hidImpl : (S.w d e * argInProof_2 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / argInProof_2 ^ 8) ^ 2 /
      ((M / argInProof_2) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / argInProof_2 ^ 8)) =
      (S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← hidImpl]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (maxWronskianRatio D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (argInProof_2 ^ 4) ^ 2 * argInProof_2 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem powBoundInProof_1920 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := oneIdentity_272 _ hz'
  obtain ⟨hnA, hep⟩ := algebraMapIdentity_603 D (S.w d) a z hz (2, s)
  have hpos : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  unfold weightedWronskianRatio at hpos
  rw [hep] at hpos
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have hb0Impl : subMemSubmodule a (algebraMap K F z) (2, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hb1 : subMemSubmodule a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / maxCoordinateValuation (S.w d) a := by
      unfold firstPairValuationRatio; rw [hb0Impl, hb1, map_mul, hu, one_mul, hnA]
    have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference; rw [hb0Impl, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact powBoundInProof_1515 S a hs.eq hs.ne X pairInProof_27 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        hNdImpl)).mp hc) hpos
  · have hb0Impl : subMemSubmodule a (algebraMap K F z) (2, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
    have hb1 : subMemSubmodule a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / maxCoordinateValuation (S.w d) a := by
      unfold firstPairValuationRatio; rw [hb0Impl, hb1, map_mul, hu, one_mul, hnA]
    have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference; rw [hb0Impl, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact powBoundInProof_1515 S a hs.eq hs.ne X pairInProof_27 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       hNdImpl)).mp hc) hpos

theorem leMaxLeftLeMaxRightEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem maxIdentity_174 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : maxCoordinateValuation w c ≠ 0) (h : ¬ firstPairValuationRatio w c < 1) : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
  have h0 : w (c 0) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold firstPairValuationRatio
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem powEqMul_52 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : logLeNatAbs (γ ^ n) = n * logLeNatAbs γ := by
  induction n with
  | zero => simp [logLeNatAbs]; rfl
  | succ n ih =>
    rw [pow_succ, (primrecSuccIdentity_101 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem powBoundInProof_1675 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (maxInProof_113 : max (S.w d (a 0)) (S.w d (a 1)) = maxCoordinateValuation (S.w d) a)
    (maxInProof_115 : max (S.w d (a 2)) (S.w d (a 3)) = maxCoordinateValuation (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8)
    (hZImpl : maxNonnegative_3 D (S.w d) δ b ≤ X ^ 2) (hembImpl : firstPairValuationRatio (S.w d) b = 1)
    (detFinThree_16 : eighthPowerGapRatio (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8)
    (nonnegativeInProof_10 : pairedWronskianRatio D (S.w d) b =
      max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2)
    (detFinThree_15 : maxWronskianRatio D (S.w d) b = maxWronskianRatio D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hNeInProof 0)) this)
  have hSubEqMvPolynomial : S.w d (a 2 ^ 8 - a 3 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨hNormIdentity_3, hSuccIdentity⟩ := leMaxLeftLeMaxRightEq_3 (S.w d) _ _ _ maxInProof_113 hbe
  obtain ⟨hConstMulIdentity, hMulLeMulOfNonnegRightIdentity_12⟩ := leMaxLeftLeMaxRightEq_3 (S.w d) _ _ _ maxInProof_115 hSubEqMvPolynomial
  have hallImpl : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← hNormIdentity_3]; simpa using hNeInProof 0
  have hNLeP : 0 < maxCoordinateValuation (S.w d) a := zero_lt_iff.mpr hN
  have hAddEqSize : logLeNatAbs (1 : Γ) = 0 := by simp [logLeNatAbs]; rfl
  obtain ⟨⟨i0, j0Impl, -, hi0Impl, -⟩, -, -⟩ := maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hSizeIdentity_2 : logLeNatAbs (maxCoordinateValuation (S.w d) a) = logLeNatAbs (maxCoordinateValuation S.finsuppStrictBound a) := by rw [← hallImpl i0, ← hi0Impl, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have hPowEqMul_10 : logLeNatAbs (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * logLeNatAbs (maxCoordinateValuation (S.w d) a) := by
    rw [S.size, h1.1, powEqMul_52 inlInr, hSizeIdentity_2]; norm_num
  have memComplSingletonIff : S.w d 2 ≠ 0 := by simpa using h2
  have hLogEqBy_38 : logLeNatAbs (S.w d 2) < 0 := by
    have hs : S.finsuppStrictBound 2 < S.finsuppStrictBound 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := ltTrichotomyAbsurdLt_5 S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, hAddEqSize] at this
  have h2aImpl : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero memComplSingletonIff (pow_ne_zero 4 (by simpa using hNeInProof 1))
    apply withZeroCoeLtCoeLt_3 hne2 hp0
    rw [map_mul, map_pow, hallImpl 1, (primrecSuccIdentity_101 memComplSingletonIff (pow_ne_zero 4 hN)).2,
      powEqMul_52 hN, hPowEqMul_10]
    push_cast
    linarith
  have hbeqImpl : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h2aImpl, sq]
  have coprimeCard : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (maxCoordinateValuation (S.w d) a ^ 4) ^ 2 := by
      rw [← hbeqImpl, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, hallImpl, hallImpl, sq]
  have hN2 : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hMulIdentity_449 : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have memOfValuationLeOne := powEqMul_120 S a e he i j hIDistinct_2 hi hj d
  have lR := powEqMul_120 S a e he k l hKDistinct hk hl d
  have hLogBound_58 := powEqMul_120 S a e he m n hMDistinct_3 hm hn d
  rw [map_mul, powIdentity_687 S a heq inlInr h1.1 i j hij d] at memOfValuationLeOne
  rw [map_mul, powIdentity_1201 S a heq inlInr h1.2.1 k l existsDenCast d] at lR
  rw [map_mul, powIdentity_791 S a heq inlInr h1.2.2 m n hmn d] at hLogBound_58
  have hr4 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hallImpl]) (by rw [map_pow, hallImpl])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, hallImpl]) (by rw [map_pow, hallImpl])
  have e8 : (maxCoordinateValuation (S.w d) a ^ 4) ^ 2 = maxCoordinateValuation (S.w d) a ^ 8 := by rw [← pow_mul]
  have primesInProof_23 : S.w d e * maxCoordinateValuation (S.w d) a ^ 8 ≤ maxWronskianRatio D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨coprimeCard, hr, hq⟩)
      rw [hq, e8] at hLogBound_58
      rw [hLogBound_58]; exact hMulIdentity_449 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := le_antisymm hr4 (not_lt.mp hr)
      rw [hr', e8] at lR
      rw [lR]; exact hMulIdentity_449 k l
  unfold maxNonnegative_3 at hZImpl
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hZImpl
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
  rw [nonnegativeInProof_10, detFinThree_15] at hA
  unfold weightedWronskianRatio at hB
  rw [detFinThree_15, hembImpl, detFinThree_16, hbeqImpl] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have hNDistinct : maxCoordinateValuation (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have hDerivativeLeMul : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) hNDistinct
  have hPowIdentity_749 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxCoordinateValuation (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ hNDistinct
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]
    apply withZeroCoeLtCoeLt_3 (mul_ne_zero memComplSingletonIff memComplSingletonIff) hDerivativeLeMul
    have hx := (primrecSuccIdentity_101 hDerivativeLeMul hNDistinct).2
    rw [hPowIdentity_749, powEqMul_52 hp0, powEqMul_52 hN, hPowEqMul_10] at hx
    rw [(primrecSuccIdentity_101 memComplSingletonIff memComplSingletonIff).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ hDerivativeLeMul] at hB
  have hL1Impl : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤
      max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hLogEqLogNonneg_39 : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxWronskianRatio D (S.w d) a := by
    rw [← memOfValuationLeOne]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * (S.w d e * maxCoordinateValuation (S.w d) a ^ 8) := by
          rw [mul_left_comm, hPowIdentity_749]
      _ ≤ _ := mul_le_mul' le_rfl primesInProof_23
  refine powBoundInProof_1313 S a heq inlInr X h1 e he d i j k l m n hij existsDenCast hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ (max (S.w d (coordinateWronskian D a 0 1)) (S.w d (coordinateWronskian D a 2 3)) / maxCoordinateValuation (S.w d) a ^ 2) ^ 2 *
          maxWronskianRatio D (S.w d) a * maxWronskianRatio D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hL1Impl 2) (hMulIdentity_449 k l)) (hMulIdentity_449 m n)
      _ = _ := by rw [mul_pow, sq (maxWronskianRatio D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8 * maxWronskianRatio D (S.w d) a *
          maxWronskianRatio D (S.w d) a ^ 2 * maxWronskianRatio D (S.w d) a :=
          mul_le_mul' (mul_le_mul' hLogEqLogNonneg_39 (pow_le_pow_left' (hMulIdentity_449 k l) 2)) (hMulIdentity_449 m n)
      _ = maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / maxCoordinateValuation (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem powBoundInProof_1562 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : subMemSubmodule a (algebraMap K F z) (0, s) = resultantIffRoots s a := by simp [subMemSubmodule, evalEqZero_3]
  rw [hb] at hr hc hZImpl
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have hNa : maxCoordinateValuation (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have valuationCondition_95 : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, evalEqZero_3, resultantIffRoots]
  obtain ⟨hSymbol_9, hValuation_5⟩ := algebraMapIdentity_603 D (S.w d) a z hz (0, true)
  rw [valuationCondition_95] at hSymbol_9 hValuation_5
  have haaImpl : existsFrameFlat (existsFrameFlat a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold ToMultisetCondition at hr
  rw [if_neg hc] at hr
  obtain ⟨hSingleIdentityDivisibility, hnb, -, -⟩ := hr
  have hNDistinct : 0 < maxCoordinateValuation (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 hNa)
  cases s
  · simp only [resultantIffRoots, Bool.false_eq_true, if_false] at hSingleIdentityDivisibility hnb hc hZImpl
    have maxInProof_113 := maxIdentity_174 (S.w d) a hNa hc
    have maxInProof_115 := maxIdentity_174 (S.w d) (existsFrameFlat a) (hSymbol_9 ▸ hNa)
      (by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1)
    rw [hSymbol_9] at maxInProof_115
    refine powBoundInProof_1675 S a a (S.δ d) X hs.eq hs.ne hP0 h2 pairInProof_27 h1 e he d maxInProof_113
      maxInProof_115 ?_ hZImpl ?_ rfl rfl rfl hoff
    · unfold eighthPowerGapRatio eighthPowerDifference at hnb
      exact (div_lt_one₀ hNDistinct).mp hnb
    · unfold firstPairValuationRatio
      rw [maxInProof_113, div_self hNa]
  · simp only [resultantIffRoots, if_true] at hSingleIdentityDivisibility hnb hc hZImpl
    rw [haaImpl] at hSingleIdentityDivisibility
    have maxInProof_113 := maxIdentity_174 (S.w d) a hNa (by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1)
    have maxInProof_115 := maxIdentity_174 (S.w d) (existsFrameFlat a) (hSymbol_9 ▸ hNa) hc
    rw [hSymbol_9] at maxInProof_115
    refine powBoundInProof_1675 S a (existsFrameFlat a) (S.δ d) X hs.eq hs.ne hP0 h2 pairInProof_27 h1 e he d
      maxInProof_113 maxInProof_115 ?_ hZImpl ?_ ?_ ?_ hValuation_5 hoff
    · unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rw [hSymbol_9] at hnb
      rw [← hd]
      exact (div_lt_one₀ hNDistinct).mp hnb
    · unfold firstPairValuationRatio
      rw [hSymbol_9]
      exact (congrArg (· / maxCoordinateValuation (S.w d) a) maxInProof_115).trans (div_self hNa)
    · unfold eighthPowerGapRatio eighthPowerDifference
      rw [hSymbol_9, ← hd]
      rfl
    · unfold pairedWronskianRatio
      rw [hSymbol_9, max_comm]
      rfl

theorem keyMapPowEq {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (h8Impl : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu hvImpl h
    by_contra hNeInProof
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hvImpl]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hvImpl] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact h8Impl)⟩
  · have eyImpl : w y = N := le_antisymm hy h
    exact ⟨key x y hx eyImpl h8Impl, eyImpl⟩

theorem powStrictBound_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : ToMultisetCondition D w δ b) (hc : ¬ firstPairValuationRatio w b < 1) :
    (∀ i, w (b i) = maxCoordinateValuation w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < maxCoordinateValuation w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ maxCoordinateValuation w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : maxCoordinateValuation w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hN
  have hac : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b :=
    univIdentity_73 _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold ToMultisetCondition at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold firstPairValuationRatio at hc h2
  unfold eighthPowerGapRatio eighthPowerDifference at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := keyMapPowEq w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, e3Impl⟩ := keyMapPowEq w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, e3Impl]

theorem powLeNonnegative_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = maxCoordinateValuation w b) (hN : maxCoordinateValuation w b ≠ 0) (h4 : w 4 < eighthPowerGapRatio w b)
    (hZImpl : maxNonnegative_3 D w δ b ≤ X ^ 2) :
    maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b ≤ X ^ 2 ∧ pairedWronskianRatio D w b * maxWronskianRatio D w b ≤ X := by
  have hem : firstPairValuationRatio w b = 1 := by
    unfold firstPairValuationRatio
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : eighthPowerGapRatio w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : weightedWronskianRatio D w b = maxWronskianRatio D w b ^ 4 * eighthPowerGapRatio w b := by
    unfold weightedWronskianRatio
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := hZImpl
  unfold maxNonnegative_3 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem existsMemEqSupUnivEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (hNeInProof : ∀ i, a i ≠ 0) :
    ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (a k))
  intro i
  unfold maxCoordinateValuation
  rw [hm]
  exact finitePlaceMaximalIdealInjEq (by simpa using hNeInProof i) (by simpa using hNeInProof m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])

theorem powIdentity_736 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine smallZeroLtIffEq S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.finsuppStrictBound (a 2) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem powBoundInProof_1279 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a) (X : Γ)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (hctr : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (hsmImpl : S.w d (a 0 ^ 8 - a 2 ^ 8) < maxCoordinateValuation (S.w d) a ^ 8)
    (hB : maxWronskianRatio D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (coordinateWronskian D a 0 2) / maxCoordinateValuation (S.w d) a ^ 2 * maxWronskianRatio D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hctr 0]; simpa using hs.ne 0
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : maxCoordinateValuation (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hMPos : 0 < maxCoordinateValuation (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have h8Impl : maxCoordinateValuation (S.w d) a ^ 8 = maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4 := by rw [← pow_add]
  have hCardLeR : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact powIdentity_736 S a inlInr h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    have := hsmImpl
    rw [hCardLeR, h8Impl, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have hLogIdentity_62 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ maxCoordinateValuation (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 := by
    have ePImpl : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have eQImpl : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm (hLogIdentity_62 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [ePImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation (S.w d) a ^ 4 :=
        le_antisymm (hLogIdentity_62 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [eQImpl, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2 ≤ maxWronskianRatio D (S.w d) a := fun i j => by
    unfold maxWronskianRatio
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4) ≤ maxWronskianRatio D (S.w d) a := by
    have l := powEqMul_120 S a e he 0 1 (by decide) (hctr 0) (hctr 1) d
    have u := powIdentity_687 S a hs.eq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have hIntegrableGtMul : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * maxWronskianRatio D (S.w d) a ≤ X := by
    have l := powEqMul_120 S a e he 0 2 (by decide) (hctr 0) (hctr 2) d
    have u := powIdentity_1201 S a hs.eq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have htargetInProof : maxWronskianRatio D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4) := by
    rw [hCardLeR, h8Impl] at hB
    have := mul_le_mul_left hB (maxCoordinateValuation (S.w d) a ^ 4 * maxCoordinateValuation (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA hIntegrableGtMul htargetInProof ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at hIntegrableGtMul htargetInProof ⊢
  generalize maxWronskianRatio D (S.w d) a = p at hA hIntegrableGtMul htargetInProof
  generalize maxCoordinateValuation (S.w d) a ^ 4 = M at hA htargetInProof hMPos hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) htargetInProof
    have h3 := (le_div_iff₀ (mul_pos hMPos hMPos)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := hIntegrableGtMul

theorem powBoundInProof_1209 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := algebraMapIdentity_603 D (S.w d) a z hz (1, s)
  generalize hb : subMemSubmodule a (algebraMap K F z) (1, s) = b at hr hc hZImpl hZN hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  have hkeyImpl : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h1Impl, -, -⟩ | ⟨h0, h1Impl, -, -⟩ <;> rw [h0, h1Impl]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩ <;> rw [h0, h1Impl, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have hb0Impl : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨hallImpl, hsmImpl⟩ := powStrictBound_136 D (S.w d) (S.δ d) b hb0Impl heq hr hc
  have htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a := by
    have e0 := hallImpl 0
    have e1 := hallImpl 1
    have e2 := hallImpl 2
    have e3Impl := hallImpl 3
    rw [hN] at e0 e1 e2 e3Impl
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h1Impl] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at e3Impl <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, e3Impl, e2, e0, e3Impl, e1]
  have hctr := existsMemEqSupUnivEq_2 S a d htop hs.ne
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hctr 0]; simpa using hs.ne 0
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < eighthPowerGapRatio (S.w d) b := by
    unfold eighthPowerGapRatio eighthPowerDifference
    rw [hkeyImpl, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr hNdImpl) 8)]
    have h2 : S.finsuppStrictBound 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have hOrderBound : S.finsuppStrictBound 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right h2.le _
        _ = S.finsuppStrictBound 2 := mul_one _
        _ < 1 := h2
    have c : S.finsuppStrictBound (4 * a 0 ^ 8) < S.finsuppStrictBound ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, hctr 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr inlInr) 8) hOrderBound
    have := mapZeroNotLtZeroLt_2 S c d
    rw [map_mul, map_pow, htop 0, ← powIdentity_736 S a inlInr h1.2.1 d] at this
    exact this
  obtain ⟨hZ1, hZ2⟩ := powLeNonnegative_5 D (S.w d) (S.δ d) b X hallImpl
    (by rw [hN]; exact hNdImpl) h4 hZImpl
  rw [hN] at hsmImpl
  rw [hkeyImpl] at hsmImpl
  refine powBoundInProof_1279 S a hs X h1 e he d htop hctr hsmImpl ?_ ?_ hoff
  · unfold eighthPowerGapRatio eighthPowerDifference at hZ1
    rwa [hE, hkeyImpl, hN] at hZ1
  · unfold pairedWronskianRatio at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h1Impl, h2, h3⟩ | ⟨h0, h1Impl, h2, h3⟩
    · have ep' : coordinateWronskian D b 0 1 = coordinateWronskian D a 0 2 := by simp only [coordinateWronskian, h0, h1Impl]
      rw [ep']; exact le_max_left _ _
    · have ep' : coordinateWronskian D b 2 3 = coordinateWronskian D a 0 2 := by simp only [coordinateWronskian, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem ltTrichotomyExfalsoEq_3 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ h8Impl, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ h8Impl, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem maxEqN {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : maxCoordinateValuation w b = N) (inlInr : N ≠ 0) (h : ¬ firstPairValuationRatio w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ maxCoordinateValuation w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [firstPairValuationRatio, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr inlInr)).mpr hlt

theorem valueNeZero_511 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem powBoundInProof_1598 (A M r maxWronskianRatio X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ maxWronskianRatio) (h2 : maxWronskianRatio ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem powBoundInProof_1275 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := oneIdentity_272 (S.w d) hz'
  have heq := hs.eq
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_511 S.finsuppStrictBound a (hs.ne 0)
  obtain ⟨hNBound_5, hEcImpl⟩ := algebraMapIdentity_603 D (S.w d) a z hz (2, s)
  have isIntegralInProof_183 : maxCoordinateValuation (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s))) = maxCoordinateValuation (S.w d) a := by
    cases s
    · exact (algebraMapIdentity_603 D (S.w d) a z hz (2, true)).1
    · have e : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) = subMemSubmodule a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e]
      exact (algebraMapIdentity_603 D (S.w d) a z hz (2, false)).1
  obtain ⟨N, hXIdentity_2⟩ : ∃ N, maxCoordinateValuation (S.w d) a = N := ⟨_, rfl⟩
  rw [hXIdentity_2] at hNBound_5 isIntegralInProof_183 hoff
  have hNdImpl : N ≠ 0 := hXIdentity_2 ▸ valueNeZero_511 (S.w d) a (hs.ne 0)
  have hr' : firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s))) = 1 ∧
      eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold ToMultisetCondition at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := maxEqN (S.w d) _ N hNBound_5 hNdImpl hc
  have hem : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) = 1 := by
    rw [firstPairValuationRatio, hNBound_5, hm1, div_self hNdImpl]
  have hm2Impl : max (S.w d (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s)) 0))
      (S.w d (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [firstPairValuationRatio, isIntegralInProof_183, div_eq_one_iff_eq hNdImpl] at h
    exact h
  have hchart : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      eighthPowerDifference (subMemSubmodule a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : subMemSubmodule a (algebraMap K F z) (2, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e2 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3Impl, map_mul, hu, one_mul] at hm2Impl
      refine ⟨hm1, by rw [max_comm]; exact hm2Impl, ?_⟩
      rw [eighthPowerDifference, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : subMemSubmodule a (algebraMap K F z) (2, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e2 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, e3Impl, map_mul, hu, one_mul] at hm2Impl
      refine ⟨hm2Impl, by rw [max_comm]; exact hm1, ?_⟩
      rw [eighthPowerDifference, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := hchart
  have hNatDegreeLeN_2 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have hEquivPermIdentity_2 : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [eighthPowerGapRatio, hNBound_5, hbe, hNatDegreeLeN_2]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [hEquivPermIdentity_2, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl)), ← hNatDegreeLeN_2] at h
    exact h
  obtain ⟨lamInProof_83, h2InProof_3⟩ := ltTrichotomyExfalsoEq_3 (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, lamInProof_82⟩ :=
    ltTrichotomyExfalsoEq_3 (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have hallImpl : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, lamInProof_83, h2InProof_3, lamInProof_82]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [hNatDegreeLeN_2, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have hPle : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have factorialInProof_189 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have hNatDegreeLeN : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra hNeInProof
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne hPle hNeInProof
    have hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm factorialInProof_189 (not_lt.mp fun lastInProof_6 => hoff ⟨hPl, lastInProof_6, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, hInsertNotMem]; exact hRs), hInsertNotMem]
      at hNeInProof
    exact hNeInProof rfl
  obtain ⟨⟨i, j, hij, hi0Impl, hj0⟩, -, -⟩ := maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ maxWronskianRatio D (S.w d) a := by
    have h := powEqMul_120 S a e he i j hIDistinct_2 hi0Impl hj0 d
    rw [map_mul, powIdentity_687 S a heq inlInr h1.1 i j hij d, hNatDegreeLeN, map_div₀, map_mul,
      hallImpl i, hallImpl j] at h
    rw [h, maxWronskianRatio, hXIdentity_2, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have lamInProof_97 : S.finsuppStrictBound 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound 2 ≤ S.finsuppStrictBound 2 * 1 := mul_le_mul_right h2InProof_4.le _
      _ < 1 := by rw [mul_one]; exact h2InProof_4
  have hlt0 : S.finsuppStrictBound (4 * a 0 ^ 8) < S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound (a 0) ^ 8 ≤ S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) lamInProof_97
  have hlt := mapZeroNotLtZeroLt_2 S hlt0 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hLeTransIdentity_84 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))).mpr hlt.le
  have hNbNonneg : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ hNdImpl)
  have hZ2 : weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := hZImpl
    unfold maxNonnegative_3 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [weightedWronskianRatio, hem, hEcImpl, hEquivPermIdentity_2, one_pow, one_pow, mul_one, one_mul, max_eq_left hLeTransIdentity_84,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ hNbNonneg, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := powBoundInProof_1598 (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (maxWronskianRatio D (S.w d) a) X _ _ (pow_ne_zero _ hNdImpl) hPle factorialInProof_189 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem leSupMemUnivEq_9 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have finrankIdentity_2 : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = maxCoordinateValuation w a ^ n → w x = maxCoordinateValuation w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < maxCoordinateValuation w a ^ 4 → w x = maxCoordinateValuation w a → w y = maxCoordinateValuation w a := by
    intro x y h hx
    apply finrankIdentity_2 4 y (by norm_num)
    have hPowLeX_3 : w (x ^ 4) = maxCoordinateValuation w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [hPowLeX_3]; exact h), hPowLeX_3]
  have equivPerm : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < maxCoordinateValuation w a ^ 4 := by rw [equivPerm]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < maxCoordinateValuation w a ^ 4 := by rw [equivPerm]; exact hR
  have h0 : w (a 0) = maxCoordinateValuation w a := by
    by_contra h0
    have h1 : w (a 1) ≠ maxCoordinateValuation w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ maxCoordinateValuation w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : maxCoordinateValuation w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ maxCoordinateValuation w a → w (a i ^ 8) < maxCoordinateValuation w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have e3Impl : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < maxCoordinateValuation w a ^ 8 := by
        rw [e3Impl]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = maxCoordinateValuation w a := tr _ _ hP' h0
  have h2 : w (a 2) = maxCoordinateValuation w a := tr _ _ hR' h0
  have hN : maxCoordinateValuation w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = maxCoordinateValuation w a
    apply finrankIdentity_2 8 _ (by norm_num)
    have pointsInProof_14 : w (a 2 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have e3Impl : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [e3Impl, Valuation.map_neg, map_mul, pointsInProof_14, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hS
        _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, pointsInProof_14]

theorem sizeUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  have e : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 0) := fun i =>
    finitePlaceMaximalIdealInjEq (by simpa using hNeInProof i) (by simpa using hNeInProof 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
  intro i
  rw [e i]
  unfold maxCoordinateValuation
  exact le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem powIdentity_768 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (hNeInProof : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (coordinateWronskian D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (coordinateWronskian D a i j) = S.w d e * S.w d Y ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 := by
  have e1 : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem powLeX_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hnx : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have hM : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hDetFinThree_33 := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  rw [hDetFinThree_33.2] at hnx
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_11 := powIdentity_768 S a e _ d 0 2 hNeInProof htop
    (powEqMul_120 S a e he 0 2 (by decide) (hallImpl 0) (hallImpl 2) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have valuationEqOne_74 := powIdentity_768 S a e _ d 1 2 hNeInProof htop
    (powEqMul_120 S a e he 1 2 (by decide) (hallImpl 1) (hallImpl 2) d)
    (powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (coordinateWronskian D a q.1 q.2) ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    intro q
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (coordinateWronskian D a 0 1) ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold pairedWronskianRatio
    rw [hDetFinThree_33.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
  have hA := le_of_mul_le_mul_right (hPowIdentityIdentity_6 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (hPowIdentityIdentity_11 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (valuationEqOne_74 ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ^ 2 * (maxWronskianRatio D (S.w d) a * maxWronskianRatio D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) * maxWronskianRatio D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem lamIdentity_134 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : eighthPowerDifference b ≠ 0) :
    equivPermLam_2 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : eighthPowerDifference b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold eighthPowerDifference
    field_simp
    linear_combination heq
  have hSubEqMvPolynomial : eighthPowerDifference b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold equivPermLam_2 symbol
  rw [hg, hD, hSubEqMvPolynomial]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = primrecGtUnpair
  generalize δ (b 2 / b 3) = wittVector
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = hNLeT_2
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem powIdentity_814 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    scaledDifferentialMinor D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold scaledDifferentialMinor deletedCoordinateMinor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3Impl,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = primrecGtUnpair
  generalize δ (b 2 / b 3) = wittVector
  field_simp
  ring

theorem powEqLam_4 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : eighthPowerDifference b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (hrestImpl : w r < w ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3)) :
    w (equivPermLam_2 D δ b) * N ^ 3 = w (lam D b) * w (scaledDifferentialMinor D δ b 0) := by
  have inlInr : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self inlInr]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self inlInr]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, powIdentity_814 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have mulBoundInProof_3 : (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * scaledDifferentialMinor D δ b 0 := by
    field_simp
  rw [lamIdentity_134 D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, mulBoundInProof_3, map_mul, map_pow, hB, one_pow, one_mul]

theorem subIdentity_196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D a i j = - coordinateWronskian D a j i := by
  unfold coordinateWronskian
  ring

theorem maxBound_161 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (coordinateWronskian D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_5 := powIdentity_768 S a e _ d 2 3 hNeInProof htop
    (powEqMul_120 S a e he 2 3 (by decide) (hallImpl 2) (hallImpl 3) d)
    (powIdentity_687 S a heq inlInr h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_11 := powIdentity_768 S a e _ d 0 2 hNeInProof htop
    (powEqMul_120 S a e he 0 2 (by decide) (hallImpl 0) (hallImpl 2) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
    (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have valuationEqOne_74 := powIdentity_768 S a e _ d 1 2 hNeInProof htop
    (powEqMul_120 S a e he 1 2 (by decide) (hallImpl 1) (hallImpl 2) d)
    (powIdentity_791 S a heq inlInr h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_8 := powIdentity_768 S a e _ d 0 3 hNeInProof htop
    (powEqMul_120 S a e he 0 3 (by decide) (hallImpl 0) (hallImpl 3) d)
    (powIdentity_791 S a heq inlInr h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have equivPerm : ∀ i j, S.w d (coordinateWronskian D a i j) = S.w d (coordinateWronskian D a j i) := fun i j => by
    rw [subIdentity_196 D a i j, Valuation.map_neg]
  have matrixInProof_86 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have hAckBound : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * maxCoordinateValuation (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (coordinateWronskian D a 0 0) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 0 1) ≤ _; rw [hPowIdentityIdentity_6]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 0 2) ≤ _; rw [hPowIdentityIdentity_11]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 0 3) ≤ _; rw [hPowIdentityIdentity_8]; exact bQ)
    | (show S.w d (coordinateWronskian D a 1 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_6]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 1 1) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 1 2) ≤ _; rw [valuationEqOne_74]; exact bQ)
    | (show S.w d (coordinateWronskian D a 1 3) ≤ _; rw [hPowIdentityIdentity_10]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 2 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_11]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 2 1) ≤ _; rw [equivPerm, valuationEqOne_74]; exact bQ)
    | (show S.w d (coordinateWronskian D a 2 2) ≤ _; simp [coordinateWronskian])
    | (show S.w d (coordinateWronskian D a 2 3) ≤ _; rw [hPowIdentityIdentity_5]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 3 0) ≤ _; rw [equivPerm, hPowIdentityIdentity_8]; exact bQ)
    | (show S.w d (coordinateWronskian D a 3 1) ≤ _; rw [equivPerm, hPowIdentityIdentity_10]; exact hAckBound)
    | (show S.w d (coordinateWronskian D a 3 2) ≤ _; rw [equivPerm, hPowIdentityIdentity_5]; exact matrixInProof_86)
    | (show S.w d (coordinateWronskian D a 3 3) ≤ _; simp [coordinateWronskian])

theorem powBoundInProof_1203 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) (b : Fin 4 → F)
    (hb : b = subMemSubmodule a (algebraMap K F z) (0, s))
    (hnn : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b)
    (hmi : S.w d (scaledDifferentialMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordinateValuation (S.w d) a ^ 3)
    (hrestImpl : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (equivPermLam_2 D (S.δ d) b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have hM : 0 < maxCoordinateValuation (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hDetFinThree_33 := algebraMapIdentity_603 D (S.w d) a z hz (0, s)
  rw [← hb] at hDetFinThree_33
  have hPowIdentity_350 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using heq
    · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, if_true]
      simp
      linear_combination (-1 : F) * heq
  have isIntegralAdjoin_72 : ∀ i, S.w d (b i) = maxCoordinateValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, htop]
  have hb0Impl : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof]
  have hbe : eighthPowerDifference b ≠ 0 := by
    rw [hb]
    unfold eighthPowerDifference
    cases s
    · simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, sub_eq_zero] using hs.off.1
    · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := powEqLam_4 D (S.δ d) (S.w d) b (maxCoordinateValuation (S.w d) a) hPowIdentity_350 (hb0Impl 1) (hb0Impl 3)
    hbe isIntegralAdjoin_72 _ rfl hrestImpl
  have hPowIdentityIdentity_6 := powIdentity_768 S a e _ d 0 1 hNeInProof htop
    (powEqMul_120 S a e he 0 1 (by decide) (hallImpl 0) (hallImpl 1) d)
    (powIdentity_687 S a heq inlInr h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
    (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
    (powIdentity_1201 S a heq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have hlam : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (coordinateWronskian D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (hb0Impl 1) (hb0Impl 3)), hb]
      cases s
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [subIdentity_196, Valuation.map_neg]
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, if_true]
        simp [coordinateWronskian]
    rw [isIntegralAdjoin_72, isIntegralAdjoin_72, ← sq, hPowIdentityIdentity_10] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have symbolInProof_6 : S.w d (equivPermLam_2 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [hlam, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := maxBound_161 S a hs inlInr h1 e he d hallImpl htop q
      rwa [hmax] at this
    have hNonnegativeEqPowLtPowLeft : S.w d (coordinateWronskian D a 0 1) ≤ pairedWronskianRatio D (S.w d) b * maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold pairedWronskianRatio
      rw [hDetFinThree_33.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian]
    rw [hPowIdentityIdentity_6] at hNonnegativeEqPowLtPowLeft
    rw [hDetFinThree_33.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep hNonnegativeEqPowLtPowLeft) hM) hnn
    exact lt_irrefl _ this
  rw [symbolInProof_6]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem addLeMul_50 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem powStrictBound_77 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (isIntegralAdjoin_72 : ∀ i, S.w d (b i) = N) (hb0Impl : ∀ i, b i ≠ 0)
    (hmainImpl : S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (isHomogeneousTotalDegree_4 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (hbal : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (frameInProof_8 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [hmainImpl]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have inlInr : N ≠ 0 := by rw [← isIntegralAdjoin_72 0]; simpa using hb0Impl 0
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self inlInr]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self inlInr]
  have h2 : w 2 < 1 := oneStrictBound_41 S d
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' hEquivEqBy
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact hEquivEqBy
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h4Impl : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_8 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h4Impl
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h4Impl
  have hIsIntegralEqBy_4 := (arithmeticAllDegreesForm K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have hE1 := addLeMul_50 w δ (S.ap d) (b 1) (b 3) (hb0Impl 3)
  have hE2Impl := addLeMul_50 w δ (S.ap d) (b 2) (b 3) (hb0Impl 3)
  rw [hh, isIntegralAdjoin_72 3, one_mul] at hE1
  rw [hB, isIntegralAdjoin_72 3, one_mul] at hE2Impl
  have hMulEqMapMul_5 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact isHomogeneousTotalDegree_4
  have hDB' : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact hbal
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hIsIntegralEqBy_4 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) hMulEqMapMul_5
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ hMulEqMapMul_5
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, isIntegralAdjoin_72 3]
    rw [div_lt_iff₀ hNLeP]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have k1Impl : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hE2Impl
    have k2Impl : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl hE1
    have hLeTransIdentity_84 : w 4 ≤ 1 := le_trans h4 hEquivEqBy
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' hLeTransIdentity_84
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := k2Impl
        _ < w T * N := mul_lt_mul_of_pos_right hDB' hNLeP
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' hLeTransIdentity_84
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := k1Impl
        _ < w T * N := mul_lt_mul_of_pos_right hMulEqMapMul_5 hNLeP
  have hDetFinThree_5 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hDetFinThree_5 hL)

theorem powBoundInProof_1221 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have heightLeFinrank : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [map_mul, map_pow, hallImpl, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (heightLeFinrank 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hEquivIdentity : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (heightLeFinrank 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, hEquivIdentity, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem powBoundInProof_1392 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : SubMatrixRelEqCases D a) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = subMemSubmodule a (algebraMap K F z) (0, s))
    (hnn : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b)
    (hmi : S.w d (scaledDifferentialMinor D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * maxCoordinateValuation (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (equivPermLam_2 D (S.δ d) b) := by
  have hNeInProof := hs.ne
  have heq := hs.eq
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
  have extInProof_11 : 0 < maxCoordinateValuation (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have isIntegralAdjoin_72 : ∀ i, S.w d (b i) = maxCoordinateValuation (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, htop]
  have hDetFinThree_6 : ∀ i, S.finsuppStrictBound (b i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hallImpl]
  have hb0Impl : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof]
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hChNonneg := algebraMapIdentity_603 D S.finsuppStrictBound a z hz (0, s)
  rw [← hb] at hChNonneg
  have he0 : e ≠ 0 := by
    rintro rfl
    apply hT0Impl
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 inlInr (by rw [← h1.1, h, map_zero])
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 inlInr (by rw [← h1.2.1, h, map_zero])
  have hT : S.finsuppStrictBound (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have hAdjoinMembership_3 : ∀ i, D (b i / b 3) = coordinateWronskian D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold coordinateWronskian
    field_simp
  have hDrestrict : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hT, map_mul, hAdjoinMembership_3, map_div₀, map_pow, hDetFinThree_6]
    have hle : S.finsuppStrictBound (coordinateWronskian D b 3 i) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr)), ← hChNonneg.2, ← hChNonneg.1]
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hChNonneg.1]; exact inlInr))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.finsuppStrictBound 2 * (S.finsuppStrictBound (coordinateWronskian D b 3 i) / maxCoordinateValuation S.finsuppStrictBound a ^ 2) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a :=
          mul_le_mul' le_rfl hle
      _ < maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0Impl) h2InProof_4
  have isHomogeneousTotalDegree_4 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have hPowIdentityIdentity_10 := powIdentity_768 S a e _ d 1 3 hNeInProof htop
      (powEqMul_120 S a e he 1 3 (by decide) (hallImpl 1) (hallImpl 3) d)
      (powIdentity_1201 S a hs.eq inlInr h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (coordinateWronskian D b 3 1) = S.w d (coordinateWronskian D a 1 3) := by
      rw [hb]
      cases s
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [subIdentity_196, Valuation.map_neg]
      · simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, if_true]
        simp [coordinateWronskian]
    rw [hAdjoinMembership_3, map_div₀, map_pow, isIntegralAdjoin_72, e1, hPowIdentityIdentity_10, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hPowIdentity_480 : S.w d ((b 2 / b 3) ^ 4 - 1) * maxCoordinateValuation (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← isIntegralAdjoin_72 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := hb0Impl 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) hR0Impl)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, isHomogeneousTotalDegree_4, ← mul_lt_mul_iff_of_pos_right extInProof_11]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          maxCoordinateValuation (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← hPowIdentity_480]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            maxCoordinateValuation (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * maxCoordinateValuation (S.w d) a ^ 4 := by
          simp only [map_mul]
  have frameInProof_8 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right extInProof_11, hPowIdentity_480, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have hmainImpl : S.w d ((b 2 / b 3) ^ 7 * scaledDifferentialMinor D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, isIntegralAdjoin_72, isIntegralAdjoin_72, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, isIntegralAdjoin_72 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact powBoundInProof_1203 D S a z hz hs inlInr h1 e he d s hallImpl htop b hb hnn hmi
    (powStrictBound_77 arithmeticAllDegreesForm D S d b _ _ isIntegralAdjoin_72 hb0Impl hmainImpl (hDrestrict 1) (hDrestrict 2) hQ frameInProof_8)

theorem subEqMul_15 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ' c 0 - scaledDifferentialMinor D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * coordinateWronskian D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * coordinateWronskian D c 1 2) := by
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold scaledDifferentialMinor deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e3Impl,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem powIdentity_1199 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (e g : F) (inlInr_2 hDetFinThree_10 : Γ)
    (inlInr : inlInr_2 ≠ 0) (hValueNeZero_27 : hDetFinThree_10 ≠ 0) (cardInProof_126 : ∀ i, S.finsuppStrictBound (c i) = inlInr_2) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.finsuppStrictBound (c 0 ^ 4 - c 1 ^ 4) = inlInr_2 ^ 4) (hR : S.finsuppStrictBound (c 0 ^ 4 - c 2 ^ 4) = inlInr_2 ^ 4)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ hDetFinThree_10 * inlInr_2 ^ 2)
    (he0 : S.finsuppStrictBound e * inlInr_2 ^ 8 = hDetFinThree_10)
    (detFinThree_24 : S.finsuppStrictBound (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < hDetFinThree_10)
    (algebraMapInProof_155 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * coordinateWronskian D c 1 3)) <
      hDetFinThree_10 * inlInr_2 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (hCoeffLeN : S.finsuppStrictBound g ≤ inlInr_2 ^ 8)
    (d : S.Dir) :
    S.w d (scaledDifferentialMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < hDetFinThree_10 * inlInr_2 ^ 7 := zero_lt_iff.mpr (mul_ne_zero hValueNeZero_27 (pow_ne_zero _ inlInr))
  have hInlInrEqZeroLtIff : 0 < inlInr_2 := zero_lt_iff.mpr inlInr
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.finsuppStrictBound (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.finsuppStrictBound 2 * inlInr_2 := fun i => by
    rw [← cardInProof_126 i]; exact hφ (c i)
  have ht1Impl : S.finsuppStrictBound ((scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [subEqMul_15, map_mul, map_mul, hR]
    have htermImpl : ∀ i j k, S.finsuppStrictBound ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * coordinateWronskian D c j k) ≤
        S.finsuppStrictBound 2 * inlInr_2 * (hDetFinThree_10 * inlInr_2 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (hplImpl j k)
    have hsum := Valuation.map_add_le S.finsuppStrictBound (Valuation.map_sub_le S.finsuppStrictBound (htermImpl 1 2 3) (htermImpl 2 1 3))
      (htermImpl 3 1 2)
    have h4 : S.finsuppStrictBound 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' h2InProof_4.le h2InProof_4.le
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * coordinateWronskian D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * coordinateWronskian D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * coordinateWronskian D c 1 2) * inlInr_2 ^ 4
        ≤ 1 * (S.finsuppStrictBound 2 * inlInr_2 * (hDetFinThree_10 * inlInr_2 ^ 2)) * inlInr_2 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.finsuppStrictBound 2 * (hDetFinThree_10 * inlInr_2 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hDetFinThree_10 * inlInr_2 ^ 7 := mul_lt_of_lt_one_left hpos h2InProof_4
  have addBound_7 : S.finsuppStrictBound ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, cardInProof_126, cardInProof_126, cardInProof_126]
    calc inlInr_2 ^ 4 * inlInr_2 * (inlInr_2 * inlInr_2) * S.finsuppStrictBound (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < inlInr_2 ^ 4 * inlInr_2 * (inlInr_2 * inlInr_2) * hDetFinThree_10 :=
          mul_lt_mul_of_pos_left detFinThree_24 (by
            exact zero_lt_iff.mpr (by simp [inlInr]))
      _ = hDetFinThree_10 * inlInr_2 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have idealMembershipAddBound : S.finsuppStrictBound ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, cardInProof_126, cardInProof_126, cardInProof_126]
    calc inlInr_2 ^ 4 * (inlInr_2 * inlInr_2 * inlInr_2) * S.finsuppStrictBound e * (S.finsuppStrictBound 2 * S.finsuppStrictBound g)
        ≤ inlInr_2 ^ 4 * (inlInr_2 * inlInr_2 * inlInr_2) * S.finsuppStrictBound e * (S.finsuppStrictBound 2 * inlInr_2 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hCoeffLeN)
      _ = S.finsuppStrictBound 2 * ((S.finsuppStrictBound e * inlInr_2 ^ 8) * inlInr_2 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < hDetFinThree_10 * inlInr_2 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos h2InProof_4
  have hsplit : scaledDifferentialMinor D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (scaledDifferentialMinor D (S.δ d) c 0 - scaledDifferentialMinor D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (scaledDifferentialMinor D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * coordinateWronskian D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (coordinateWronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.finsuppStrictBound (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      hDetFinThree_10 * inlInr_2 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, cardInProof_126, cardInProof_126, cardInProof_126, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine subEqZeroMapZeroEq_2 S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ht1Impl algebraMapInProof_155)) addBound_7)) idealMembershipAddBound)

theorem powIdentity_972 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (powBoundInProof_1221 S a heq inlInr hP hallImpl d) ?_
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have heightLeFinrank : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [map_mul, map_pow, hallImpl, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (heightLeFinrank 1)]
  by_contra hlt
  rw [not_le] at hlt
  have hEquivIdentity : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (heightLeFinrank 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt hEquivIdentity zero_le zero_le))

theorem powIdentity_1153 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (hP : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a) :
    S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
  have h2InProof_4 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.finsuppStrictBound (a x ^ 4 + t * a y ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, hallImpl]
      · rcases ht with rfl | rfl <;> simp [hallImpl]
  have hs1 : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, hallImpl, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ inlInr)) h2InProof_4), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) * S.finsuppStrictBound (a 2 ^ 4 + a 3 ^ 4) =
      S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) * S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.finsuppStrictBound (a 2 ^ 4 - a 3 ^ 4) * S.finsuppStrictBound (a 2 ^ 4 + a 3 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ inlInr)))
  exact absurd prod (ne_of_lt this)

theorem powBoundInProof_1829 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hNeInProof := hs.ne
  have htop := leSupMemUnivEq_9 (S.w d) a hs.eq hon.1 hon.2.1
  have hallImpl := sizeUnfoldEq S a hNeInProof d htop
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hallImpl 0]; simpa using hNeInProof 0
  have hem : 1 ≤ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold ToMultisetCondition at hR
  rw [if_neg hc] at hR
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := hZImpl
  unfold maxNonnegative_3 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have symbolInProof_6 : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨powLeX_6 S a z hz X hs inlInr h1 e he d s hallImpl htop hnx, ?_⟩
  have hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (powBoundInProof_1392 arithmeticAllDegreesForm D S a z hz hs inlInr hT0Impl h1 e he d s hallImpl htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) symbolInProof_6
  · have algebraMapInProof_155 := NoncongruentCase.powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      pairInProof_27 hX hjm hnuImpl hallImpl
    have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hNeInProof 0
    have hChNonneg := algebraMapIdentity_603 D S.finsuppStrictBound a z hz (0, s)
    have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (0, s)) i j) ≤
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
      rw [← hChNonneg.2, ← hChNonneg.1]
      unfold maxWronskianRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hChNonneg.1]; exact inlInr))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.finsuppStrictBound (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have hCoeffLeN : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, hallImpl]
      · rw [map_pow, hallImpl]
      · rw [map_mul, map_pow, map_pow, hallImpl, hallImpl, ← pow_add]
    have hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have h0Impl : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 inlInr
      rw [← h1.2.1, h0Impl, map_zero]
    cases s
    · have hk : equivPermLam 0 a = subMemSubmodule a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have hm := powIdentity_1199 S (subMemSubmodule a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) inlInr hValueNeZero_27
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hallImpl])
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hNeInProof])
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using h1.1) (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using h1.2.1) hplImpl he.1
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3] using (he.2 1 3 (by decide) (hallImpl 1) (hallImpl 3)).2)
        (by rw [← hk]; exact ((algebraMapInProof_155 0).2))
        (by simp only [subMemSubmodule, resultantIffRoots, evalEqZero_3]; simp; linear_combination hs.eq) hCoeffLeN d
      have e0 : subMemSubmodule a (algebraMap K F z) (0, false) 0 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e1 : subMemSubmodule a (algebraMap K F z) (0, false) 1 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e2 : subMemSubmodule a (algebraMap K F z) (0, false) 2 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      have e3Impl : subMemSubmodule a (algebraMap K F z) (0, false) 3 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
      rw [e0, e1, e2, e3Impl] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ hInsertNotMem
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : equivPermLam 2 a = subMemSubmodule a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [equivPermLam, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have hm := powIdentity_1199 S (subMemSubmodule a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) inlInr hValueNeZero_27
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hallImpl])
        (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hNeInProof])
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] using
          powIdentity_1153 S a hs.eq inlInr h1.1 hallImpl)
        (by
          have : S.finsuppStrictBound (a 2 ^ 4 - a 0 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat] using this) hplImpl he.1
        (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian] using (he.2 3 1 (by decide) (hallImpl 3) (hallImpl 1)).2)
        (by rw [← hk]; exact ((algebraMapInProof_155 2).2))
        (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; linear_combination hs.eq) hCoeffLeN d
      have hNatDegreeLeN := powIdentity_972 S a hs.eq inlInr h1.1 hallImpl d
      have hPowIdentity_132 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : subMemSubmodule a (algebraMap K F z) (0, true) 0 = a 2 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e1 : subMemSubmodule a (algebraMap K F z) (0, true) 1 = a 3 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e2 : subMemSubmodule a (algebraMap K F z) (0, true) 2 = a 0 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      have e3Impl : subMemSubmodule a (algebraMap K F z) (0, true) 3 = a 1 := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
      rw [e0, e1, e2, e3Impl] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, hNatDegreeLeN,
        hPowIdentity_132] at hm
      apply mul_right_cancel₀ hInsertNotMem
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact powBoundInProof_1221 S a hs.eq inlInr h1.1 hallImpl d
    · simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

theorem leSupMemUnivEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = maxCoordinateValuation w a ^ 4 → w (a i) = maxCoordinateValuation w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordinateValuation w a ^ 4 → w (a i) = maxCoordinateValuation w a →
      w (a j) = maxCoordinateValuation w a := by
    intro i j hd hi
    apply h4
    have hMemIccIdentity : w (a i ^ 4) = maxCoordinateValuation w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [hMemIccIdentity]; exact hd), hMemIccIdentity]
  have hMulMemAdjoin : ∀ i j, w (a i ^ 4 - a j ^ 4) < maxCoordinateValuation w a ^ 4 → w (a j ^ 4 - a i ^ 4) < maxCoordinateValuation w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have hValuationIdentity_22 : ∀ i, w (a i) < maxCoordinateValuation w a → w (a i ^ 8) < maxCoordinateValuation w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨h01Impl, hAddSubgroupBound, h12⟩ := hon
  have h0 : w (a 0) = maxCoordinateValuation w a := by
    by_contra h0
    have analyticAtInProof := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (hMulMemAdjoin 0 1 h01Impl) h)
    have l2Impl := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (hMulMemAdjoin 0 2 hAddSubgroupBound) h)
    have expLeNorm : w (a 3) < maxCoordinateValuation w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < maxCoordinateValuation w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (hValuationIdentity_22 1 l1) (hValuationIdentity_22 2 l2Impl))) (hValuationIdentity_22 0 analyticAtInProof))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : maxCoordinateValuation w a = w (a t) := ht
    have hallImpl : ∀ t, w (a t) < maxCoordinateValuation w a := by intro t; fin_cases t <;> assumption
    have hlt := hallImpl t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 h01Impl h0
  have h2 := hp 0 2 hAddSubgroupBound h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < maxCoordinateValuation w a ^ 4 := lt_of_le_of_lt zero_le h01Impl
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < maxCoordinateValuation w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hy
        _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 := mul_lt_mul_of_pos_right (hMulMemAdjoin 0 1 h01Impl) hpos
    have pointsInProof_14 : w (a 2 ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have coreCondition_54 : w (a 3) ^ 8 = maxCoordinateValuation w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [pointsInProof_14]; exact hP), pointsInProof_14]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp coreCondition_54.ge)

theorem nonnegativeEqMax_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    pairedWronskianRatio D w (subMemSubmodule a (algebraMap K F z) (1, s)) =
      max (w (coordinateWronskian D a 0 2)) (w (coordinateWronskian D a 1 3)) / maxCoordinateValuation w a ^ 2 := by
  have hA := (algebraMapIdentity_603 D w a z hz (1, s)).1
  unfold pairedWronskianRatio
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / maxCoordinateValuation w a ^ 2) (max_comm _ _)

theorem existsMemEqSupUnivEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (a k))
  intro i
  have hle : S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a t) := ht
  rw [ht'] at hlt
  have h := mapZeroNotLtZeroLt_2 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem algebraMapLeX_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s))) ≤ X := by
  unfold ToMultisetCondition at hr
  rw [if_neg hc] at hr
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    unfold maxNonnegative_3
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem powBoundInProof_1928 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (tendstoGtRel_3 : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := leSupMemUnivEq_2 (S.w d) a heq hon
  have hL : ∀ u v, S.w d (coordinateWronskian D a u v / (a u * a v)) = S.w d (coordinateWronskian D a u v) * (maxCoordinateValuation (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have hLe : ∀ u v, S.w d (coordinateWronskian D a u v / (a u * a v)) ≤ maxWronskianRatio D (S.w d) a := fun u v => by
    rw [hL, maxWronskianRatio, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set notBallCountable := pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) with hnc
  have hknImpl : S.w d (coordinateWronskian D a k l / (a k * a l)) ≤ notBallCountable := by
    rw [hL, hnc, nonnegativeEqMax_7 D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ hZImpl
    rw [← (algebraMapIdentity_603 D (S.w d) a z hz (1, s)).2]
    unfold maxNonnegative_3
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := powIdentity_523 (S.w d) e _ _ _ _ _ _ _ _ _
    (powEqMul_120 S a e he i j hIDistinct_2 hi hj d)
    (powEqMul_120 S a e he k l hKDistinct hk hl d)
    (powEqMul_120 S a e he m n hMDistinct_3 hm hn d)
    (powIdentity_687 S a heq hN h1.1 i j hij d)
    (powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d)
    (powIdentity_791 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact tendstoGtRel_3 hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ S.w d (coordinateWronskian D a k l / (a k * a l)) := by
        rw [← powEqMul_120 S a e he i j hIDistinct_2 hi hj d,
          ← powEqMul_120 S a e he k l hKDistinct hk hl d, map_mul, map_mul,
          powIdentity_687 S a heq hN h1.1 i j hij d,
          powIdentity_1201 S a heq hN h1.2.1 k l existsDenCast d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (coordinateWronskian D a i j / (a i * a j)) ^ 2 * S.w d (coordinateWronskian D a k l / (a k * a l)) *
            S.w d (coordinateWronskian D a m n / (a m * a n))
          ≤ maxWronskianRatio D (S.w d) a * notBallCountable * notBallCountable * maxWronskianRatio D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hLe i j) (hA.trans hknImpl)) hknImpl) (hLe m n)
        _ = (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (coordinateWronskian D a i j / (a i * a j)) * S.w d (coordinateWronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (coordinateWronskian D a m n / (a m * a n))
        ≤ maxWronskianRatio D (S.w d) a * (notBallCountable * notBallCountable) * maxWronskianRatio D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (hLe i j) (mul_le_mul' hknImpl hknImpl)) (hLe m n)
      _ = (notBallCountable * maxWronskianRatio D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem powBoundInProof_1047 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have prodEqMul := hA.mul (h ^ 2) (h ^ 2)
  have maxLeMaxRightMap := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at maxLeMaxRightMap
  rw [a2] at prodEqMul
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 prodEqMul maxLeMaxRightMap
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine maxLeMaxRightMap.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) prodEqMul
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem mkSingleIdentity {F : Type} [Field F]
    (hEvalIdentity_12 powIdentity_1224 basisDerivation_2 mkSingle derivationRestrictScalars_2 basisDerivationMkSingle_3 basisDerivationMkSingle_2 derivationInProof_136 basisDerivationMkSingle h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : basisDerivationMkSingle_2 = h ^ 8 * derivationRestrictScalars_2 + E * basisDerivationMkSingle_3 + e1) (r2 : basisDerivationMkSingle_3 = 8 * h ^ 7 * powIdentity_1224 + e2)
    (addBound : derivationRestrictScalars_2 = 2 * (4 * B ^ 7 * hEvalIdentity_12 + (B ^ 4 - 1) + ρ)) (zMod_4 : derivationInProof_136 = 8 * B ^ 7 * basisDerivation_2)
    (hboundaryEq : basisDerivationMkSingle = h ^ 8 * derivationInProof_136 + E * (8 * h ^ 7 * mkSingle)) :
    h ^ 4 * E * (mkSingle / h) * ((basisDerivationMkSingle_2 * mkSingle - powIdentity_1224 * basisDerivationMkSingle) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (mkSingle / h) * (B ^ 8 * (4 * ((hEvalIdentity_12 * mkSingle - powIdentity_1224 * basisDerivation_2) / (B * h))) +
        ((B ^ 4 - 1) * (mkSingle / h) + ρ * (mkSingle / h) + (E * e2 + e1) * (mkSingle / h) / (2 * h ^ 8))) := by
  subst r1 r2 addBound zMod_4 hboundaryEq
  field_simp
  ring

theorem lamIdentity_142 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1)
    (ofMulPow_2 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (coeffInProof_53 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (hPowEqOne_4 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (k1Impl : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (k2Impl : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (k3 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (equivPermLam_2 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : eighthPowerDifference b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold eighthPowerDifference
    rw [mul_pow, hPowEqOne_4, one_mul]
    field_simp
  have hcoefImpl : eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold eighthPowerDifference
    rw [mul_pow, hPowEqOne_4, one_mul]
    field_simp
  have derivationInProof_133 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using coeffInProof_53)]
  have listHeightLog : b 1 / b 3 ≠ 0 := div_ne_zero hb1 coeffInProof_53
  have residueEqZero_2 : equivPermLam_2 D δ b = eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (eighthPowerDifference b / b 3 ^ 8) (b 1 / b 3) := by
    unfold equivPermLam_2; ring
  rw [residueEqZero_2, hcoefImpl, hbe, hL]
  rw [hL] at k1Impl k2Impl k3
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with hBallIdentity_2
  set L := D h / h with hLdef
  set J := 4 * symbol D δ B h with hJdef
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have he2Impl := powBoundInProof_1047 w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have hidImpl := mkSingleIdentity (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) listHeightLog hB0 hE ofMulPow_2
    (by ring) (by ring) (by field_simp; ring)
    (by rw [hBallIdentity_2, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have hmainImpl : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [hLdef, hJdef]; unfold symbol
    rw [← hidImpl]; ring
  rw [hmainImpl]
  have hw2Impl : w 2 ≠ 0 := by simpa using ofMulPow_2
  have hJ0Impl : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le k2Impl)
  have sumFinsuppEquivProdFinsuppInProof_3 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have hB2 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ k2Impl
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) hB2) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ k2Impl
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact k3
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have t3Impl : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, derivationInProof_133, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact k3)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl he2Impl
          _ = w 2 * w E := by rw [derivationInProof_133, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, derivationInProof_133, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hw2Impl, one_mul, one_mul] at this
  have hrestImpl : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [sumFinsuppEquivProdFinsuppInProof_3]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt k1Impl t2)) t3Impl)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, sumFinsuppEquivProdFinsuppInProof_3, map_pow, derivationInProof_133, one_pow,
    one_mul]

theorem mulBoundInProof_503 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (c : F) (hc4Impl : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hc4Impl, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have prodEqMul := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 prodEqMul m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, hc4Impl] at prodEqMul
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc4Impl
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine prodEqMul.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem powIdentity_1120 {F : Type} [Field F]
    (x y t c hMonomialIdentityIdentity hSubmoduleZModIdentity_7 hLeAddRightIdentity_2 hAlgebraMapIdentity_37 derivationDerivation_2 powIdentity_1224 detFinThree_33 detFinThree_32 detFinThree_36 φ rangeNatDegree_2 algebraMapIdentity_8 Dt Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((detFinThree_32 * ((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) - detFinThree_36 * (c * ((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (Dt * hSubmoduleZModIdentity_7 - hLeAddRightIdentity_2 * algebraMapIdentity_8) - rangeNatDegree_2 * (t * hSubmoduleZModIdentity_7 - hLeAddRightIdentity_2 * y) + hMonomialIdentityIdentity * (t * algebraMapIdentity_8 - Dt * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((detFinThree_32 - detFinThree_33 - φ * (c * ((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2))) / (c * (x / y))) *
        (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) -
      4 * ((detFinThree_36 - powIdentity_1224 - φ * ((t * algebraMapIdentity_8 - y * Dt) / t ^ 2)) / (y / t)) *
        (((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2) / (x / y)) +
      4 * ((detFinThree_33 - c * derivationDerivation_2 - x / y * hAlgebraMapIdentity_37) / (c * (x / y))) * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) +
      4 * hAlgebraMapIdentity_37 / c * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) -
      4 * ((hMonomialIdentityIdentity - x / y * hSubmoduleZModIdentity_7 - y * derivationDerivation_2) / x) * (((t * algebraMapIdentity_8 - y * Dt) / t ^ 2) / (y / t)) +
      4 * ((hSubmoduleZModIdentity_7 - y / t * hLeAddRightIdentity_2 - t * powIdentity_1224) / y) * (((y * rangeNatDegree_2 - x * algebraMapIdentity_8) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem denLeMul {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem symbolStrictBound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : IsHomogeneousSubalgebraCondition 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hc4Impl : c ^ 4 = 1) (hDrestrict : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (l2Impl : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hc4Impl
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hc4Impl, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have isHomogeneousTotalDegree_4 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hMulEqPow_6 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, hDrestrict, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have detIsHomogeneous : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have hMulEqMulLtOfLtOneLeft : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [hMulEqPow_6] at hφ1
  have hφ2 := hφ (y / t)
  rw [isHomogeneousTotalDegree_4] at hφ2
  have maxLeMaxRightMap := hA.mul c (x / y)
  have modelInProof := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at modelInProof
  have sizeInProof := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at sizeInProof
  simp only [Nat.cast_ofNat] at maxLeMaxRightMap modelInProof sizeInProof
  unfold symbol
  rw [isHomogeneousTotalDegree_4, hMulEqPow_6, powIdentity_1120 x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, detIsHomogeneous, dA]
  have hMulNeMulNeZero_9 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using hMulNeMulNeZero_9
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := denLeMul w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 l2Impl
  have t2 := denLeMul w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have t3Impl := denLeMul w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (maxLeMaxRightMap.trans (le_of_eq (by rw [map_mul]))) l2Impl
  have ltOfLeOfNeSubAddCancel := denLeMul w _ _ (D y / y - D t / t) Λ h2' hx
    (modelInProof.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) l2Impl
  have powBoundInProof_10 := denLeMul w _ _ (D x / x - D y / y) Λ h2' hy
    (sizeInProof.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have univPiFinset : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (mulBoundInProof_503 w δ hA h2' c hc4Impl) l2Impl
  have L := fun {u v : F} (hu : w u < Λ) (hvImpl : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu hvImpl),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu hvImpl)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt hMulEqMulLtOfLtOneLeft)).1 (t2.trans_lt hMulEqMulLtOfLtOneLeft)).2 (t3Impl.trans_lt hMulEqMulLtOfLtOneLeft)).1
    (univPiFinset.trans_lt hMulEqMulLtOfLtOneLeft)).1 (ltOfLeOfNeSubAddCancel.trans_lt hMulEqMulLtOfLtOneLeft)).2 (powBoundInProof_10.trans_lt hMulEqMulLtOfLtOneLeft)).1

theorem powEqAlgebraMap_19 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have hAlgebraMapIdentity_32 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, hAlgebraMapIdentity_32, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, hAlgebraMapIdentity_32]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, hAlgebraMapIdentity_32]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem lamIdentity_146 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (hb0Impl : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (coeffInProof_53 : b 3 ≠ 0) (Q : F) (hQ : S.finsuppStrictBound Q = maxWronskianRatio D S.finsuppStrictBound a) (hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0)
    (hn : S.finsuppStrictBound (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < maxWronskianRatio D S.finsuppStrictBound a * S.finsuppStrictBound (b 0 * b 1 * b 3))
    (l1 : S.finsuppStrictBound (D (b 0) / b 0 - D (b 1) / b 1) ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (l2Impl : S.finsuppStrictBound (D (b 1) / b 1 - D (b 3) / b 3) ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hL0Impl : S.finsuppStrictBound (lam D b) ≤ maxWronskianRatio D S.finsuppStrictBound a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (frameInProof_4 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (hk1Impl : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (equivPermLam_2 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, hLe_107, hB⟩ := powEqAlgebraMap_19 (S.w d) z hz (b 0 / b 1) frameInProof_4
  set c := algebraMap K F κ with hCEqAdd
  have hc4Impl : c ^ 4 = 1 := by rw [hCEqAdd, ← map_pow, hLe_107, map_one]
  have hPowEqOne_4 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hc4Impl, one_pow]
  have hDrestrict : D c = 0 := Derivation.map_algebraMap D κ
  have subgroupEquivIdentity := S.subgroupEquivIdentity
  have hJ0Impl := symbolStrictBound D S.finsuppStrictBound S.δ0 (S.δ d) subgroupEquivIdentity φ hφ hs0 (b 0) (b 1) (b 3) c Q
    hb0Impl hb1 coeffInProof_53 hc4Impl hDrestrict (maxWronskianRatio D S.finsuppStrictBound a) hep l1 l2Impl hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with hJdef
  have hJcImpl : S.finsuppStrictBound J = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact hJ0Impl)
  have hJdImpl : S.w d J = S.w d Q := subEqZeroMapZeroEq_2 S (by rw [hQ]; exact hJ0Impl) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have frameInProof_8 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, hc4Impl, one_mul]
  have k1Impl : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [frameInProof_8, map_mul, hJdImpl]; exact hk1Impl
  have k2Impl : S.w d (2 * lam D b) < S.w d J := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hJcImpl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (lam D b) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a := mul_le_mul' le_rfl hL0Impl
      _ < maxWronskianRatio D S.finsuppStrictBound a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have k3 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ k1Impl
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have idealInProof_67 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl idealInProof_67) le_rfl
      _ = _ := by rw [mul_one]
  have hEImpl : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, hPowEqOne_4, one_mul]; exact hE
  have hrel := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) (oneStrictBound_41 S d) (S.ap d)).2
  rw [lamIdentity_142 D (S.w d) (S.δ d) (S.ap d) (oneStrictBound_41 S d) ofMulPow_2 hrel b
    hb1 coeffInProof_53 hw c hPowEqOne_4 hB hEImpl k1Impl k2Impl k3, hJdImpl]

theorem addIdentity_867 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor equivPermLam
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem addIdentity_1003 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold scaledDifferentialMinor deletedCoordinateMinor equivPermLam
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem powLtMul_2 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have extInProof_11 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero extInProof_11))
      _ = 1 := mul_inv_cancel₀ extInProof_11
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem mulStrictBound_28 {F : Type} [Field F] (w : Valuation F Γ) (N maxWronskianRatio : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = maxWronskianRatio) (hep : maxWronskianRatio ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (algebraMapInProof_155 : w (n * R - P * (t * m)) < maxWronskianRatio * N ^ 7) (hm : w (m / (x * y) - e * u) < maxWronskianRatio)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < maxWronskianRatio * w (x * y * t) := by
  have hR0Impl : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have hMulNeMulNeZero_9 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have hPowEqZeroLtIff_3 : 0 < maxWronskianRatio * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have b2Impl : w (P * t * (x * y) * (m / (x * y) - e * u)) < maxWronskianRatio * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * maxWronskianRatio := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = maxWronskianRatio * N ^ 7 := mul_comm _ _
  have b3Impl : w (P * (x * y * t) * e * (2 * s)) < maxWronskianRatio * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, hMulNeMulNeZero_9, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (maxWronskianRatio * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < maxWronskianRatio * N ^ 7 := mul_lt_of_lt_one_left hPowEqZeroLtIff_3 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < maxWronskianRatio * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt algebraMapInProof_155 b2Impl)) b3Impl)
  rw [key, map_div₀, hR, hMulNeMulNeZero_9, div_eq_mul_inv]
  have extInProof_11 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < maxWronskianRatio * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero extInProof_11))
    _ = maxWronskianRatio * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ extInProof_11, mul_one]

theorem powStrictBound_144 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with hxdef
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have hLamIdentity_2 : w x ≤ N ^ 4 := by
    have h4Impl : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h4Impl 1) (h4Impl 3))
      (Valuation.map_sub_le _ (h4Impl 0) (h4Impl 2))
  refine lt_of_le_of_ne hLamIdentity_2 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [hxdef]; linear_combination heq
  have hNDistinct : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have finsuppSingle_53 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left hNDistinct h2
  have hbig : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hbig]; exact finsuppSingle_53), hbig]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left hNDistinct h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem powLeX_4 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (algebraMapInProof_155 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 ^ 2 +
      (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3) * (equivPermLam k a 1 * coordinateWronskian D (equivPermLam k a) 2 3)) <
        maxWronskianRatio D S.finsuppStrictBound a ^ 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 6 ∧
    S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam k a) 0 * (equivPermLam k a 0 ^ 4 - equivPermLam k a 2 ^ 4) -
      (equivPermLam k a 0 ^ 4 - equivPermLam k a 1 ^ 4) * (equivPermLam k a 2 * coordinateWronskian D (equivPermLam k a) 1 3)) <
        maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    change S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := leSupMemUnivEq_2 (S.w d) a hs.eq hon
  have hallImpl := existsMemEqSupUnivEq_8 S a d htd
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have hSmallIdentity_3 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i => le_of_eq (hallImpl i)
  have algebraMapLePow_2 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have := algebraMapLePow_2 0 1
    rw [h0, zero_mul] at this
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.finsuppStrictBound (a 0) * S.finsuppStrictBound (a 0) = maxCoordinateValuation S.finsuppStrictBound a ^ 2 := by rw [hallImpl 0, sq]
  have pdiv : ∀ i j k l, S.finsuppStrictBound (coordinateWronskian D a i j / (a k * a l)) ≤ maxWronskianRatio D S.finsuppStrictBound a := fun i j k l => by
    rw [map_div₀, map_mul, hallImpl k, hallImpl l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact algebraMapLePow_2 i j
  have dl : ∀ i j, S.finsuppStrictBound (D (a i) / a i - D (a j) / a j) ≤ maxWronskianRatio D S.finsuppStrictBound a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = coordinateWronskian D a j i / (a j * a i) := by
      unfold coordinateWronskian; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have hDetFinThree_43 := powStrictBound_144 S.finsuppStrictBound a (maxCoordinateValuation S.finsuppStrictBound a) hN hSmallIdentity_3 hle hs.eq h1.2.1
  have matroidInProof_9 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    subEqZeroMapZeroEq_2 S (by rw [h1.2.1]; exact hDetFinThree_43) d
  have hPowIdentity_664 : S.finsuppStrictBound (a 1 ^ 4 - a 3 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact hDetFinThree_43)
  have hPowIdentity_361 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have hlam : S.w d (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← powEqMul_120 S a e he 2 3 (by decide) (hallImpl 2) (hallImpl 3) d, map_mul,
      powIdentity_687 S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have hR0Impl : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have hAevalEqSubEqZero : S.finsuppStrictBound (a 1 ^ 4 - a 0 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have hValGt : ∀ u v : F, S.finsuppStrictBound u = maxCoordinateValuation S.finsuppStrictBound a ^ 4 → S.finsuppStrictBound v = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (u * e * v) = maxWronskianRatio D S.finsuppStrictBound a := fun u v hu hvImpl => by
    rw [map_mul, map_mul, hu, hvImpl, ← he.1, mul_comm (maxCoordinateValuation S.finsuppStrictBound a ^ 4), mul_assoc, ← pow_add]
  have hE := algebraMapLeX_2 S a z X d s hr hc hZImpl
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, hPowIdentity_361, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : subMemSubmodule a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have E1Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * coordinateWronskian D a 0 2)) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := (algebraMapInProof_155 1).2
    rw [addIdentity_867] at E1Impl
    have hn := mulStrictBound_28 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (coordinateWronskian D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN hSmallIdentity_3 hPowIdentity_664
      hAevalEqSubEqZero he.1 hep (hallImpl 0) (hallImpl 2) (hallImpl 3) (hs.ne 0) (hs.ne 2) E1Impl
      (he.2 0 2 (by decide) (hallImpl 0) (hallImpl 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 2 2)
        (powBoundInProof_1145 S a 3 3)) (powBoundInProof_1145 S a 1 3))
    have hLogEqBy_24 : lam D ![a 0, a 2, a 1, a 3] = -(coordinateWronskian D a 2 3 / (a 2 * a 3)) := by
      unfold lam coordinateWronskian; simp; ring
    have frameInProof_4 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordinateValuation (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have locInProof_62 := lamIdentity_146 arithmeticAllDegreesForm D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (hValGt _ _ hAevalEqSubEqZero hPowIdentity_664) hep hn
      (dl 0 2) (dl 2 3) (by rw [hLogEqBy_24, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [frameInProof_4, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [frameInProof_4, hLogEqBy_24, Valuation.map_neg, hlam, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), matroidInProof_9]
        exact powLtMul_2 _ _ _ _ hR0Impl hed hP0 hNdImpl hon.1)
    rw [locInProof_62, hLogEqBy_24, Valuation.map_neg, hlam, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), matroidInProof_9] at hE
    exact hE
  | true =>
    have hch : subMemSubmodule a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have subalgebraInProof_4 : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (equivPermLam 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * coordinateWronskian D a 1 3)) < maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 7 := (algebraMapInProof_155 0).2
    rw [addIdentity_1003] at subalgebraInProof_4
    have hn := mulStrictBound_28 S.finsuppStrictBound (maxCoordinateValuation S.finsuppStrictBound a) (maxWronskianRatio D S.finsuppStrictBound a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (coordinateWronskian D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN hSmallIdentity_3 h1.2.1
      h1.1 he.1 hep (hallImpl 1) (hallImpl 3) (hallImpl 2) (hs.ne 1) (hs.ne 3) subalgebraInProof_4
      (he.2 1 3 (by decide) (hallImpl 1) (hallImpl 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 1)
        (powBoundInProof_1145 S a 0 0)) (powBoundInProof_1145 S a 0 2))
    have hLogEqBy_24 : lam D ![a 1, a 3, a 0, a 2] = coordinateWronskian D a 2 3 / (a 2 * a 3) := by
      unfold lam coordinateWronskian; simp; ring
    have frameInProof_4 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / maxCoordinateValuation (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, matroidInProof_9]
    have locInProof_62 := lamIdentity_146 arithmeticAllDegreesForm D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (hValGt _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [hLogEqBy_24]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [frameInProof_4, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hNdImpl))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [frameInProof_4, hLogEqBy_24, hlam, map_mul, map_mul]
        exact powLtMul_2 _ _ _ _ hR0Impl hed hP0 hNdImpl hon.1)
    rw [locInProof_62, hLogEqBy_24, hlam, map_mul, map_mul] at hE
    exact hE


theorem powBoundInProof_1810 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (1, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    change S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact powBoundInProof_1928 S a z X hz hs.eq hN pairInProof_27 h1 e he d s hZImpl hon
    (fun hPR => powLeX_4 arithmeticAllDegreesForm D S a z X hz hs h1 e he
      (powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl
        (existsMemEqSupUnivEq_8 S a d (leSupMemUnivEq_2 (S.w d) a hs.eq hon)))
      d s hr hc hZImpl hon hPR)

theorem leSupMemUnivEq_8 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation w a ^ 4) :
    ∀ i, w (a i) = maxCoordinateValuation w a := by
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ maxCoordinateValuation w a → w (a i ^ n) < maxCoordinateValuation w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) ≠ maxCoordinateValuation w a →
      w (a i ^ 4 - a j ^ 4) = maxCoordinateValuation w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = maxCoordinateValuation w a → w (a j) ≠ maxCoordinateValuation w a →
      w (a j ^ 4 - a i ^ 4) = maxCoordinateValuation w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨h01Impl, hAddSubgroupBound, h12⟩ := hon
  have c0 : w (a 0) = maxCoordinateValuation w a → w (a 1) = maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at h01Impl; exact lt_irrefl _ h01Impl,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at hAddSubgroupBound; exact lt_irrefl _ hAddSubgroupBound⟩
  have c1 : w (a 1) = maxCoordinateValuation w a → w (a 0) = maxCoordinateValuation w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at h01Impl; exact lt_irrefl _ h01Impl
  have c2 : w (a 2) = maxCoordinateValuation w a → w (a 0) = maxCoordinateValuation w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at hAddSubgroupBound; exact lt_irrefl _ hAddSubgroupBound
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = maxCoordinateValuation w a := hk.symm
  have hN : maxCoordinateValuation w a ≠ 0 := by
    intro h0
    have h4 := h01Impl
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = maxCoordinateValuation w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = maxCoordinateValuation w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < maxCoordinateValuation w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have finsuppSingle_53 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show maxCoordinateValuation w a ^ 8 = maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * maxCoordinateValuation w a ^ 4 := mul_le_mul' le_rfl hS
          _ < maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 := mul_lt_mul_of_pos_right h01Impl hpos
      have h8Impl := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ finsuppSingle_53, map_pow, h2] at h8Impl
      exact lt_irrefl _ h8Impl
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ maxCoordinateValuation w a := fun h => h0 (c1 h)
    have n2Impl : w (a 2) ≠ maxCoordinateValuation w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = maxCoordinateValuation w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' n2Impl
      · exact hk'
    have hPowEqBy_34 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = maxCoordinateValuation w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ hPowEqBy_34, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < maxCoordinateValuation w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) n2Impl)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem powBoundInProof_1206 (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem nonnegativeEqMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    pairedWronskianRatio D w (subMemSubmodule a (algebraMap K F z) (2, s)) =
      max (w (coordinateWronskian D a 0 3)) (w (coordinateWronskian D a 1 2)) / maxCoordinateValuation w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    oneIdentity_272 w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (coordinateWronskian D a 2 1) = w (coordinateWronskian D a 1 2) := by
    rw [show coordinateWronskian D a 2 1 = -coordinateWronskian D a 1 2 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  unfold pairedWronskianRatio
  rw [(algebraMapIdentity_603 D w a z hz (2, s)).1]
  cases s
  · have e1 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * coordinateWronskian D a 0 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz]; ring
    have e2 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * coordinateWronskian D a 2 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * coordinateWronskian D a 2 1 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, Derivation.leibniz]; ring
    have e2 : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * coordinateWronskian D a 0 3 := by
      simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem powBoundInProof_1135 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h' : S.finsuppStrictBound (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := leSupMemUnivEq_8 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, existsDenCast, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maxChoiceInlEq S.finsuppStrictBound a pairInProof_27
  have hIDistinct_2 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hKDistinct : k ≠ l := by rcases existsDenCast with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMDistinct_3 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a →
      S.w d (coordinateWronskian D a x y) / maxCoordinateValuation (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, powEqMul_120 S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have univIdentityBound : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [nonnegativeEqMax_6 D (S.w d) a z hz s,
      ← powIdentity_791 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n hMDistinct_3 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hDetFinThree_9 : ∀ x y, x ≠ y → S.finsuppStrictBound (a x) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a y) = maxCoordinateValuation S.finsuppStrictBound a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(algebraMapIdentity_603 D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [← powIdentity_687 S a hs.eq hN h1.1 i j hij d]; exact hDetFinThree_9 i j hIDistinct_2 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) := by
    rw [← powIdentity_1201 S a hs.eq hN h1.2.1 k l existsDenCast d]; exact hDetFinThree_9 k l hKDistinct hk hl
  have hZImpl := (algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (2, s) hr).1
  have hNeInProof : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) *
      maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hZImpl)
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := powBoundInProof_1206 _ _ _ _ _ _ X hq univIdentityBound hP hR hNeInProof
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem powBoundInProof_1326 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem powBoundInProof_957 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact powBoundInProof_1135 pderivInProof_11 D S a z X hz hs ht pairInProof_27 h1 e he d s hr hon hq
  · exact powBoundInProof_1326 (S.w d) a e X hq (hH hq)

theorem algebraMapLeX (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) ≤ X := by
  have hZImpl := (algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold ToMultisetCondition at hR
  rw [if_neg hc] at hR
  have hnb : eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) <
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ hZImpl)
  unfold maxNonnegative_3
  rw [if_pos hnb]
  exact le_max_right _ _

theorem compatInProof_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.subgroupEquivIdentity
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.finsuppStrictBound g * S.finsuppStrictBound (S.δ d h - S.δ0 h - φ * D h) ≤ S.finsuppStrictBound g * (S.finsuppStrictBound 2 * S.finsuppStrictBound h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound g * S.finsuppStrictBound h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.finsuppStrictBound h * S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound h * (S.finsuppStrictBound 2 * S.finsuppStrictBound g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound g * S.finsuppStrictBound h) := by rw [mul_left_comm, mul_comm (S.finsuppStrictBound h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem symbolIdentity_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem subLtOne_43 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem mulLtOne_8 {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hz1Impl : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    subLtOne_43 w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := subLtOne_43 w x h2 (le_of_eq hx1) hx2
  have hZBound_5 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have hz4Impl : w (ζ ^ 4 - 1) < 1 :=
    subLtOne_43 w (ζ ^ 4) h2 (by rw [map_pow, hz1Impl, one_pow])
      (by rw [← pow_mul]; exact hZBound_5)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    subLtOne_43 w (ζ ^ 2) h2 (by rw [map_pow, hz1Impl, one_pow])
      (by rw [← pow_mul]; exact hz4Impl)
  have hzzImpl : w (ζ - 1) < 1 := subLtOne_43 w ζ h2 (le_of_eq hz1Impl) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hzzImpl)
  rw [map_mul, hz1Impl, one_mul]
  exact hxx

theorem symbolIdentity_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (hCastSuccIdentity : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [hCastSuccIdentity, hL]
  field_simp
  ring

theorem symbolIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aevalMvPolynomial_21 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    equivPermLam_2 D δ (subMemSubmodule a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((coordinateWronskian D a 1 3 / (a 1 * a 3)) *
      ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have hValueNonneg_2 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hc : subMemSubmodule a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hValueNonneg_2 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero hValueNonneg_2 h2) h1
  have hCastSuccIdentity : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
  have hs := symbolIdentity_11 D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (coordinateWronskian D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 hCastSuccIdentity hL
  rw [← hs, hc]
  simp only [equivPermLam_2, eighthPowerDifference, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have hplImpl : coordinateWronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * coordinateWronskian D a 1 3 := by
    simp [coordinateWronskian, Derivation.leibniz, aevalMvPolynomial_21]
    ring
  rw [hplImpl]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (coordinateWronskian D a 1 3 * S) * heq

theorem powBoundInProof_1837 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hz1Impl : w ζ = 1 := by
    have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : maxCoordinateValuation w ![1, 0, 0, ζ] = 1 := by
    unfold maxCoordinateValuation
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [hz1Impl]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := arithmeticAllDegreesForm K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have hd1Impl : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with hTdef
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [hTdef]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, hz1Impl, one_mul]
    exact hT
  · rw [map_mul, map_mul, hz1Impl, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' hOneBound_37 hd1Impl
      _ = w 2 := one_mul _

theorem subStrictBound_8 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have hv0Impl : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr hv0Impl) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem addIdentity_899 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    deletedCoordinateMinor D a b 0 = b 1 * coordinateWronskian D a 2 3 - b 2 * coordinateWronskian D a 1 3 + b 3 * coordinateWronskian D a 1 2 := by
  unfold deletedCoordinateMinor coordinateWronskian
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem symbolEqMul_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + deletedCoordinateMinor D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * coordinateWronskian D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * coordinateWronskian D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [addIdentity_899]
  unfold symbol
  simp only [Function.comp, coordinateWronskian]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem symbolLtT {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT0Impl : T ≠ 0)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2) :
    S.finsuppStrictBound (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => inlInr (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := compatInProof_2 S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * coordinateWronskian D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * coordinateWronskian D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * coordinateWronskian D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * coordinateWronskian D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * coordinateWronskian D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := symbolEqMul_9 D (S.δ d) a h1 h2 h3
    rw [addIdentity_899] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold scaledDifferentialMinor
    rw [addIdentity_899, e1]
    simp only [Function.comp, coordinateWronskian]
    field_simp
    ring
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.finsuppStrictBound (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self inlInr]
  have hex : ∀ i, S.finsuppStrictBound (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.finsuppStrictBound 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.finsuppStrictBound (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.finsuppStrictBound 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.finsuppStrictBound u ≤ S.finsuppStrictBound 2 * N →
      S.finsuppStrictBound (u * coordinateWronskian D a i j) ≤ S.finsuppStrictBound 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (hplImpl i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw2Impl.le hw2Impl.le
  have hPowBound_4 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero inlInr inlInr) inlInr
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.finsuppStrictBound 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.finsuppStrictBound 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.finsuppStrictBound 2 * N * (T * N ^ 2) = S.finsuppStrictBound 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ hPowBound_4]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr hT0Impl) hw2Impl

theorem symbolLtPow {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT : S.finsuppStrictBound e * N ^ 8 = T) (hT0Impl : T ≠ 0)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0) ≤ T * N ^ 3)
    (hnuImpl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) ≤
      S.finsuppStrictBound 2 * T ^ 2 * N ^ 6) :
    S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr hT0Impl
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  have hNeInProof : ∀ i, a i ≠ 0 := fun i h0 => inlInr (by rw [← hN i, h0, map_zero])
  have hs := symbolLtT S d a N T hN inlInr hT0Impl hplImpl
  have hsub : ∀ x y : F, ∀ g : Γ, S.finsuppStrictBound x < g → S.finsuppStrictBound y < g → S.finsuppStrictBound (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.finsuppStrictBound x ≤ T → S.finsuppStrictBound y < T → S.finsuppStrictBound (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.finsuppStrictBound x * S.finsuppStrictBound y ≤ T * S.finsuppStrictBound y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have hMLeR_2 : ∀ x y : F, S.finsuppStrictBound x < T → S.finsuppStrictBound y ≤ T → S.finsuppStrictBound (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.finsuppStrictBound (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.finsuppStrictBound (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have hMulEqBy_185 : S.finsuppStrictBound (coordinateWronskian D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (coordinateWronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have hPowBound_4 : S.finsuppStrictBound (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have hM0Impl : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, hPowBound_4]
    exact (div_le_iff₀ (pow_pos hNLeP 3)).mpr hm
  have hn : S.finsuppStrictBound ((scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3))) ≤ S.finsuppStrictBound 2 * T ^ 2 := by
    have e1 : (scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        coordinateWronskian D a 1 3 / (a 1 * a 3) * (coordinateWronskian D a 2 3 / (a 2 * a 3)) =
        (scaledDifferentialMinor D S.δ0 a 0 ^ 2 + a 1 * a 2 * coordinateWronskian D a 1 3 * coordinateWronskian D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := hNeInProof 1; have := hNeInProof 2; have := hNeInProof 3
      field_simp
    rw [e1, map_div₀, map_pow, hPowBound_4, ← pow_mul]
    exact (div_le_iff₀ (pow_pos hNLeP _)).mpr hnuImpl
  have h4 : ∀ i j, S.finsuppStrictBound (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have hLogIdentity_13 : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (hLogIdentity_13 0 2)
  have hc2Impl : S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (hLogIdentity_13 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.finsuppStrictBound ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.finsuppStrictBound 2 ≤ 1 := le_of_lt h2
  have hc : S.finsuppStrictBound ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have hPowEqPowAdd_2 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, hPowEqPowAdd_2]; exact mul_le_mul' hc2Impl (hsq 0 2)
    · rw [map_mul, map_mul, hPowEqPowAdd_2]
      calc S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) hc2Impl
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := coordinateWronskian D a 1 3 / (a 1 * a 3) with hLdef
  set l23 := coordinateWronskian D a 2 3 / (a 2 * a 3) with detFinThree_42
  set M0 := scaledDifferentialMinor D S.δ0 a 0 / (a 1 * a 2 * a 3) with detFinThree_38
  set subIsSymm := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with hCEqAdd
  have key : (L + subIsSymm) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (subIsSymm + M0) * (2 * (L - M0) + (subIsSymm + M0)) := by
    rw [hCEqAdd]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.finsuppStrictBound e ^ 2 * (S.finsuppStrictBound 2 * S.finsuppStrictBound c) ≤ S.finsuppStrictBound e ^ 2 * (S.finsuppStrictBound 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.finsuppStrictBound 2 * (S.finsuppStrictBound e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.finsuppStrictBound 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact hMLeR_2 _ _ h13 (Valuation.map_sub_le _ hL hMulEqBy_185)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound L * S.finsuppStrictBound M0 ≤ S.finsuppStrictBound 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) hM0Impl
      _ = S.finsuppStrictBound 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine hMLeR_2 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL hM0Impl)
      _ = T := one_mul _

theorem symbolEqMul_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (aevalMvPolynomial_21 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, aevalMvPolynomial_21, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = coordinateWronskian D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem algebraMapEqPow_10 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T argInProof_2 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hNeInProof : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.finsuppStrictBound (a i) = N) (inlInr : N ≠ 0) (hT : S.finsuppStrictBound e * N ^ 8 = T) (hT0Impl : T ≠ 0)
    (hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.finsuppStrictBound ((coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = argInProof_2) (hInsertNotMem : S.w d (a 0 ^ 4 - a 2 ^ 4) < argInProof_2 ^ 4)
    (hNatDegreeLeN_2 : S.w d (a 1 ^ 4 - a 2 ^ 4) < argInProof_2 ^ 4) :
    S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have hAlgebraMapEqMapPow_3 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalMvPolynomial_21 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [symbolIdentity_13 D (S.δ d) a _ hAlgebraMapEqMapPow_3 aevalMvPolynomial_21 heq hNeInProof hbe htwo]
  generalize algebraMap K F z = ζ at hAlgebraMapEqMapPow_3 aevalMvPolynomial_21 ⊢
  have hValueNonneg_2 : ζ ≠ 0 := by
    intro h0
    rw [h0] at hAlgebraMapEqMapPow_3
    norm_num at hAlgebraMapEqMapPow_3
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have h2InProof_3 : S.w d 2 < 1 := oneStrictBound_41 S d
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hCardEqBy_9 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h2InProof_3)
  have hOneIdentityIdentity_4 : S.w d ζ = 1 := oneIdentity_272 (S.w d) hAlgebraMapEqMapPow_3
  have hOneIdentityIdentity_5 : S.finsuppStrictBound ζ = 1 := oneIdentity_272 S.finsuppStrictBound hAlgebraMapEqMapPow_3
  have hProdNeZeroIffDistinct : argInProof_2 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have hz4Impl : S.finsuppStrictBound (ζ ^ 4 - 1) < 1 := by
    have hZBound_5 : S.finsuppStrictBound ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, hAlgebraMapEqMapPow_3, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact memComplSingletonIff
    exact subLtOne_43 S.finsuppStrictBound (ζ ^ 4) memComplSingletonIff (by rw [map_pow, hOneIdentityIdentity_5, one_pow]) hZBound_5
  have hLtOfLtOfLeIdentity : (0 : Γ) < T := zero_lt_iff.mpr hT0Impl
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact hT0Impl hT.symm
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 inlInr hR.symm
  have hAevalGtElim : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 inlInr hQ.symm
  have hv0Impl : S.finsuppStrictBound (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have hValuationEqZeroLtIff_3 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 hR0Impl) hAevalGtElim))
  have hu : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    refine subStrictBound_8 S.finsuppStrictBound _ _ memComplSingletonIff ?_
    rw [hv0Impl]
    exact hu2
  have hPowEqBy_103 : S.finsuppStrictBound (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have hL0Impl : S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) = (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl hPowEqBy_103
  have basisInProof_18 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have hR2Impl : S.finsuppStrictBound (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [hR2Impl]
    have e1 : coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (coordinateWronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.finsuppStrictBound e * (S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.finsuppStrictBound 2 * (S.finsuppStrictBound e * S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.finsuppStrictBound 2 * (S.finsuppStrictBound e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left hLtOfLtOfLeIdentity memComplSingletonIff
  have hPowEqPowLePowRight_3 : S.w d (2 * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hv0Impl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ S.finsuppStrictBound 2 * T := mul_le_mul' le_rfl hL0Impl
      _ < T := mul_lt_of_lt_one_left hLtOfLtOfLeIdentity memComplSingletonIff
  have hIsPrimitiveRootEqMapOfInjective : S.w d ((ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine mapZeroNotLtZeroLt_2 S ?_ d
    rw [hv0Impl, map_mul]
    calc S.finsuppStrictBound (ζ ^ 4 - 1) * S.finsuppStrictBound (coordinateWronskian D a 1 3 / (a 1 * a 3)) ≤ S.finsuppStrictBound (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl hL0Impl
      _ < T := mul_lt_of_lt_one_left hLtOfLtOfLeIdentity hz4Impl
  have hsmImpl : ∀ g : F, S.w d g < argInProof_2 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 hProdNeZeroIffDistinct))).mpr hg
  have hRs := hsmImpl _ hInsertNotMem
  have hQs := hsmImpl _ hNatDegreeLeN_2
  have hOneBound_30 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, hOneIdentityIdentity_4, hd, hd, one_mul, div_self hProdNeZeroIffDistinct]
  have algebraMapInProof_161 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right hValuationEqZeroLtIff_3 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, hOneIdentityIdentity_5, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 inlInr)]
    exact hz4Impl
  have coefficientNormInProof : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, basisInProof_18, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine algebraMapInProof_161 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, hOneIdentityIdentity_4, one_pow, one_mul]
    exact hRs
  have hPowLeX_3 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have hNatDegreeLeN_3 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact mulLtOne_8 (S.w d) ζ (a 2 / a 1) h2InProof_3 hAlgebraMapEqMapPow_3 hPowLeX_3
  have hE := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) h2InProof_3 (S.ap d)).2 (ζ * a 2 / a 1) hNatDegreeLeN_3
  have realInProof_66 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine subEqZeroMapZeroEq_2 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, hAlgebraMapEqMapPow_3]
      field_simp
      ring
    have hg : S.finsuppStrictBound (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 inlInr), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) memComplSingletonIff
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 inlInr))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, hOneBound_30, one_pow]
  have hL2 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact hPowEqPowLePowRight_3
  have hM3 : S.w d (coordinateWronskian D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [basisInProof_18, realInProof_66, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine algebraMapInProof_161 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have hT2Impl : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl hCardEqBy_9) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := powBoundInProof_1837 arithmeticAllDegreesForm (K := K) (S.w d) (S.δ d) h2InProof_3 (S.ap d) ζ hAlgebraMapEqMapPow_3
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self hProdNeZeroIffDistinct]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, hOneIdentityIdentity_4, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans hCardEqBy_9 (le_of_lt h2InProof_3)) A
        _ = S.w d 2 := by rw [hOneIdentityIdentity_4, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have coefficientNormMvPolynomial : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (coordinateWronskian D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, hOneBound_30, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have hcoordEach_2 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, hOneBound_30, one_pow, one_mul]
    exact hIsPrimitiveRootEqMapOfInjective
  have hdiff := symbolEqMul_8 D (S.δ d) a ζ hValueNonneg_2 aevalMvPolynomial_21 h1 h2 h3
  have hbrImpl : (coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (coordinateWronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have hrestImpl : S.w d ((coordinateWronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (coordinateWronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (coordinateWronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (coordinateWronskian D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (coordinateWronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, hOneBound_30, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ coefficientNormInProof hT2Impl) coefficientNormMvPolynomial) hcoordEach_2
  have sumFinsuppEquivProdFinsuppInProof_3 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, hOneBound_30, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self hProdNeZeroIffDistinct, one_pow]
  rw [hbrImpl, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ hrestImpl, map_mul, hu, basisInProof_18, sumFinsuppEquivProdFinsuppInProof_3, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem nIdentity_58 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : maxCoordinateValuation w b = N := by
  unfold maxCoordinateValuation
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem xEqY_110 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem mapDivDivSelfEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a) : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  have hd0Impl : S.w d (a 0) ≠ 0 := by simpa using hNeInProof 0
  have honeImpl : ∀ i, S.finsuppStrictBound (a i / a 0) = 1 := fun i => by
    have hd1Impl : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self hd0Impl
    have h0 : S.finsuppStrictBound (a i / a 0) ≠ 0 := by simpa using div_ne_zero (hNeInProof i) (hNeInProof 0)
    refine finitePlaceMaximalIdealInjEq h0 one_ne_zero ?_ ?_
    · rw [← S.size d, hd1Impl]
    · rw [S.hPrimrecSuccEqZero, ← map_one S.finsuppStrictBound, S.hPrimrecSuccEqZero]
  have hi : ∀ i, S.finsuppStrictBound (a i) = S.finsuppStrictBound (a 0) := fun i => by
    have h := honeImpl i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using hNeInProof 0)] at h
    exact h
  intro i
  rw [nIdentity_58 S.finsuppStrictBound a (S.finsuppStrictBound (a 0)) hi, hi i]

theorem powBoundInProof_1269 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (inlInr : N ≠ 0) (h : derivativeInProof_2 D w δ b ≤ c) :
    w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) ≤ c * N ^ 6 := by
  have hnA := nIdentity_58 w b N hb
  unfold derivativeInProof_2 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold equivPerm_6 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaledDifferentialMinor D δ b 0 ^ 2 + b 1 * b 2 * coordinateWronskian D b 1 3 * coordinateWronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ inlInr)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem unfoldMatrixEq_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat a) 0 = scaledDifferentialMinor D δ a 2 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  try ring

theorem powLeX_5 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := leSupMemUnivEq_8 (S.w d) a hs.eq hon
  have hw0 := mapDivDivSelfEq S a hs.ne d hd
  have inlInr : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : maxCoordinateValuation S.finsuppStrictBound a ^ 2 ≠ 0 := pow_ne_zero _ inlInr
  have hsup : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hadmImpl : maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
    unfold maxWronskianRatio
    exact div_mul_cancel₀ _ hN2
  have hplImpl : ∀ i j, S.finsuppStrictBound (coordinateWronskian D a i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    rw [hadmImpl]; exact hsup i j
  have hT0Impl : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h := hplImpl 0 1
    rw [h0, zero_mul] at h
    exact hs.atTopAlgebraMap 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hMaxBound_5 : ∀ k, S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 a) (Finset.mem_univ k)) hjm
    unfold scaledMinorValuationRatio at h
    have e : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) / maxCoordinateValuation S.finsuppStrictBound a ^ 3 * maxCoordinateValuation S.finsuppStrictBound a ^ 3 = S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ inlInr)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have hDerivativeLeMul := powBoundInProof_1269 D S.finsuppStrictBound S.δ0 a _ _ hw0 inlInr (hnuImpl 0)
  have hu2 := symbolLtPow S d a e _ _ hs.eq hw0 inlInr he.1 hT0Impl hplImpl
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (hMaxBound_5 0) hDerivativeLeMul
  have cF := algebraMapEqPow_10 arithmeticAllDegreesForm S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 inlInr
    he.1 hT0Impl hplImpl (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have hb0Impl : existsFrameFlat a 0 = a 2 := rfl
  have hb1 : existsFrameFlat a 1 = a 3 := rfl
  have hb2 : existsFrameFlat a 2 = a 0 := rfl
  have coeffInProof_53 : existsFrameFlat a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, existsFrameFlat a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have hPowIdentity_350 : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 = existsFrameFlat a 1 ^ 8 + existsFrameFlat a 2 ^ 8 := by
    rw [hb0Impl, hb1, hb2, coeffInProof_53]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, existsFrameFlat a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have hPowDistinct_16 : existsFrameFlat a 0 ^ 8 + existsFrameFlat a 3 ^ 8 ≠ 0 := by
    rw [hb0Impl, coeffInProof_53]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have hMulIdentityEqSqrt : ∀ i, S.finsuppStrictBound (existsFrameFlat a i) = maxCoordinateValuation S.finsuppStrictBound a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (existsFrameFlat a i) = maxCoordinateValuation (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have hPowEqBy_113 : ∀ i j, S.finsuppStrictBound (coordinateWronskian D (existsFrameFlat a) i j) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold coordinateWronskian
    rw [hk, hl]
    exact hplImpl k l
  have hmb : S.finsuppStrictBound (scaledDifferentialMinor D S.δ0 (existsFrameFlat a) 0) ≤ maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation S.finsuppStrictBound a ^ 3 := by
    rw [unfoldMatrixEq_8]; exact hMaxBound_5 2
  have hPowBoundIdentity_30 := powBoundInProof_1269 D S.finsuppStrictBound S.δ0 (existsFrameFlat a) _ _ hMulIdentityEqSqrt inlInr (hnuImpl 2)
  have hInlInrIdentity_10 := symbolLtPow S d (existsFrameFlat a) e _ _ hPowIdentity_350 hMulIdentityEqSqrt inlInr he.1 hT0Impl hPowEqBy_113
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb hPowBoundIdentity_30
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have hQ2Impl : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have hsmImpl : S.finsuppStrictBound ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ inlInr)
    rw [hdiff, hQ2Impl, map_mul]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (powBoundInProof_1145 S a 1 2)
            (powBoundInProof_1145 S a 3 0))
      _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.finsuppStrictBound (existsFrameFlat a 1 ^ 4 - existsFrameFlat a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [hb1, hb2]
    refine xEqY_110 ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ hsmImpl, hQ2Impl, ← pow_mul]
  have hNatDegreeLeN_2 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine xEqY_110 ?_
    rw [← map_pow, ← map_pow]
    exact subEqZeroMapZeroEq_2 S hsmImpl d
  have hRb : S.finsuppStrictBound (existsFrameFlat a 0 ^ 4 - existsFrameFlat a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    rw [hb0Impl, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have hMulLeMax_2 : S.w d (existsFrameFlat a 0 ^ 4 - existsFrameFlat a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    rw [hb0Impl, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have hPowEqBy_321 : S.w d (existsFrameFlat a 1 ^ 4 - existsFrameFlat a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 := by
    rw [hb1, hb2, hNatDegreeLeN_2]; exact hon.2.2
  have gam_2 := algebraMapEqPow_10 arithmeticAllDegreesForm S d (existsFrameFlat a) z hz e _ _ _ hPowIdentity_350 hneb hPowDistinct_16 hMulIdentityEqSqrt inlInr
    he.1 hT0Impl hPowEqBy_113 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 hInlInrIdentity_10 hRb hQb hdb hMulLeMax_2 hPowEqBy_321
  have hch : subMemSubmodule a (algebraMap K F z) (2, true) = subMemSubmodule (existsFrameFlat a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  have hV : S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, gam_2, hb0Impl, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), hNatDegreeLeN_2]
  have hE := algebraMapLeX pderivInProof_11 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem powBoundInProof_1315 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir)
    (s : Bool)
    (hr : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)))
    (hc : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (2, s)) < 1)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (hZN : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact powBoundInProof_957 pderivInProof_11 D S a z X hz hs ht pairInProof_27 h1 e he d s hr hon
    (fun hq => powLeX_5 arithmeticAllDegreesForm pderivInProof_11 D S a z X hz hs ht h1 e he hjm hnuImpl d s hr hc
      hon hq)

end LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3

theorem powBoundInProof_1355 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨hZImpl, hZN⟩ := algebraMapBound_50 pderivInProof_11 D S a z X hz hs ht d (f, s) hq
  by_cases hc : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1643 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1377 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
    · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1920 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < maxCoordinateValuation (S.w d) a ^ 4
    · fin_cases f
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1829 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1810 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1315 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
    · fin_cases f
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1562 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1209 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon
      · exact LtOfMulLtMulOfLeLtOneOfMulLtLeftTheory_3.powBoundInProof_1275 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d s hq hc hZImpl hZN hon

theorem toLexPrimrecSuccLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem mapZeroAbsurdLt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have derivationInProof_133 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr derivationInProof_133
  have hValuationDistinct_8 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_16 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (toLexPrimrecSuccLt hValuationDistinct_16 hValuationDistinct_8 hc)))
    · have := finitePlaceMaximalIdealInjEq hValuationDistinct_8 hValuationDistinct_16 hc.symm (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply toLexPrimrecSuccLt ((Valuation.ne_zero_iff _).mpr hg) derivationInProof_133
  rw [S.size, S.size]
  exact hl

theorem leAntisymmNotLtEq_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g h : F} (d : S.Dir) (hg : S.finsuppStrictBound g ≤ S.finsuppStrictBound h)
    (hd : S.w d h ≤ S.w d g) : S.finsuppStrictBound g = S.finsuppStrictBound h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (mapZeroAbsurdLt_3 S hlt d) (not_lt.mpr hd))

theorem algebraMapEqOne_20 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have h8Impl : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h8Impl, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h8Impl, one_pow])

theorem mapMulOneMulEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ maxCoordinateValuation V c = maxCoordinateValuation V a ∧ maxWronskianRatio D V c = maxWronskianRatio D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (coordinateWronskian D c i j) = V (coordinateWronskian D a (σ i) (σ j)) := fun i j => by
    have e : coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (σ i) (σ j) := by
      simp only [coordinateWronskian, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : maxCoordinateValuation V c = maxCoordinateValuation V a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem mulIdentity_1572 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, subMemSubmodule a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

theorem powBoundInProof_1309 (E Q N t maxWronskianRatio P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ maxWronskianRatio * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * maxWronskianRatio) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (maxWronskianRatio * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * maxWronskianRatio) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem powBoundInProof_1015 (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1637 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem powBoundInProof_1183 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.finsuppStrictBound (2 * y ^ 4) < S.finsuppStrictBound (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have haddImpl : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (mapZeroAbsurdLt_3 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, haddImpl, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem powBoundInProof_1945 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.finsuppStrictBound (2 * x ^ 4 * y ^ 4) < S.finsuppStrictBound ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have haddImpl : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (mapZeroAbsurdLt_3 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, haddImpl, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem powBoundInProof_1563 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hle0 : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ k)
  have inlInr : 0 < maxCoordinateValuation S.finsuppStrictBound a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (hle0 0)
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have hs2Impl : ∀ y x : F, S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound x = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (2 * y ^ 4) < S.finsuppStrictBound x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos inlInr 4) h2)
  have hEquivIdentity : ∀ x y : F, S.finsuppStrictBound x ≤ maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (x ^ 4 - y ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (2 * x ^ 4 * y ^ 4) < S.finsuppStrictBound ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos inlInr 4) (pow_pos inlInr 4)) h2)
  have hPermIdentity : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have hPowEqLinearCombination : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have e12Impl : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (powBoundInProof_1637 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (powBoundInProof_1637 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (powBoundInProof_1945 S d _ _ _ _ m e12Impl hi hj
        (hEquivIdentity _ _ (hle0 1) (hle0 2) h1.2.2)))
    · exact Or.inl (powBoundInProof_1637 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (powBoundInProof_1637 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPowEqLinearCombination hi hj
        (hs2Impl _ _ (hle0 2) h1.2.1)))
    · exact Or.inr (Or.inl (powBoundInProof_1637 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (powBoundInProof_1637 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPermIdentity hi hj (hs2Impl _ _ (hle0 1) h1.1))
    · exact Or.inr (Or.inr (powBoundInProof_1945 S d _ _ _ _ m e12Impl hj hi
        (hEquivIdentity _ _ (hle0 1) (hle0 2) h1.2.2)))
    · exact Or.inr (Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPowEqLinearCombination hj hi
        (hs2Impl _ _ (hle0 2) h1.2.1)))
    · exact Or.inl (powBoundInProof_1183 S d _ _ _ _ m hPermIdentity hj hi (hs2Impl _ _ (hle0 1) h1.1))
    · exact absurd rfl hij
  have := powBoundInProof_1015 _ _ _ m _ (powBoundInProof_1637 _ _ _ _ (hle 0) (hle 1))
    (powBoundInProof_1637 _ _ _ _ (hle 0) (hle 2)) (powBoundInProof_1637 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem powBoundInProof_1611 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : maxCoordinateValuation (S.w d) c = maxCoordinateValuation (S.w d) a) (hep : maxWronskianRatio D (S.w d) c = maxWronskianRatio D (S.w d) a)
    (hem : firstPairValuationRatio (S.w d) c < 1) (hR : ¬ ToMultisetCondition D (S.w d) (S.δ d) c)
    (hxi : max (firstWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) a) (scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * maxCoordinateValuation (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have hle0 : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have inlInr : 0 < maxCoordinateValuation (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have hValuation_4 : firstPairValuationRatio (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / maxCoordinateValuation (S.w d) a := by
    rw [firstPairValuationRatio, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < maxCoordinateValuation (S.w d) a := by
    rw [hValuation_4] at hem
    exact (div_lt_one₀ inlInr).mp hem
  have hX1 : max (firstWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) a) (scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a) ^ 2 ≤ X := by
    rw [ToMultisetCondition, if_pos hem, hep] at hR
    by_cases hp : firstWronskianRatio D (S.w d) c < firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a
    · have hq : firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) a ≤ scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', hMaxInProof_10, hMaxInProof_9⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.finsuppStrictBound (a i') = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨l', hLtInProof_24, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.finsuppStrictBound (a l') = maxCoordinateValuation S.finsuppStrictBound a := by
      rcases le_total (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (pairInProof_27 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (pairInProof_27 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [hMaxInProof_10]
      rcases hLtInProof_24 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (leAntisymmNotLtEq_2 S d ((hle0 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have hkN : S.w d (a k) = maxCoordinateValuation (S.w d) a := hk.symm
  have hk0Impl : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.finsuppStrictBound (a k)
    exact (leAntisymmNotLtEq_2 S d ((hle0 k).trans hl.le)
      ((hle l).trans hkN.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, hMaxInProof_10] at hkN
    rw [hkN] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨hCardEqBy_14, hdiff⟩ := he.2 k i' hki hk0Impl hi'0
  have hEigenspaceEqAnalyticAt : S.finsuppStrictBound (e * (a k ^ 8 + a i' ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [map_mul, hCardEqBy_14, he.1]
  have h0 : S.finsuppStrictBound (coordinateWronskian D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.finsuppStrictBound (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [hEigenspaceEqAnalyticAt]
    exact hdiff
  have hVeqImpl := Valuation.map_eq_of_sub_lt _ (mapZeroAbsurdLt_3 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = maxCoordinateValuation (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, hkN]
    rw [map_pow, map_pow, hkN, hMaxInProof_10]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have hNormEqLtOfLeOfLt : firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) a = S.w d (a i') := by
    rw [hValuation_4, div_mul_cancel₀ _ inlInr.ne', hMaxInProof_10]
  have ht0Impl : 0 < firstPairValuationRatio (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at hNormEqLtOfLeOfLt
    exact (hpos i').ne' hNormEqLtOfLeOfLt.symm
  have hP : S.w d (coordinateWronskian D a k i') = S.w d e * maxCoordinateValuation (S.w d) a ^ 8 *
      (maxCoordinateValuation (S.w d) a * (firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, hkN, ← hNormEqLtOfLeOfLt] at hVeqImpl
    exact (div_eq_iff (mul_pos inlInr (mul_pos ht0Impl inlInr)).ne').mp hVeqImpl
  have hplImpl : S.w d (coordinateWronskian D a k i') ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [hMaxInProof_10]; exact le_max_left _ _)
    (by rw [hMaxInProof_10]; exact le_max_right _ _)
  rw [← hNormEqLtOfLeOfLt] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (powBoundInProof_1309 _ _ _ _ _ _ inlInr ht0Impl hP hplImpl hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (powBoundInProof_1309 _ _ _ _ _ _ inlInr ht0Impl hP hplImpl hQ.2).trans hXe

theorem powBoundInProof_1780 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hd' : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold xi2 at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := mulIdentity_1572 a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact algebraMapEqOne_20 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨hcvImpl, hnA, hep⟩ := mapMulOneMulEq D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have h01Impl : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact powBoundInProof_1611 D S a _ X hs pairInProof_27 e he d (σ 0) (σ 1) h01Impl (hcvImpl 0) (hcvImpl 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => powBoundInProof_1563 S a hs h1 d (σ 0) (σ 1) h01Impl m hi hj)

theorem mapZeroZeroLtIffLt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g h : F) (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have hNatDegreeEqPolynomial : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hNatDegreeEqPolynomial
  have hg0 : S.finsuppStrictBound g ≠ 0 := by simpa using hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have hlex : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
      conv_lhs => rw [xEqHahnSeries h1, xEqHahnSeries h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (hlex hg0 listHeightLog).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at h2
      exact absurd h2 (lt_irrefl _)
  exact (hlex hgd hNatDegreeEqPolynomial).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem maxBound_171 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ firstPairValuationRatio w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : maxCoordinateValuation w c = 0
  · rw [hN]
    exact zero_le'
  simp only [firstPairValuationRatio, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem maxLeAntisymmEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := by
  have hm : max (w (a i)) (w (a j)) = maxCoordinateValuation w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem powBoundInProof_1740 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0) (hB : S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound a ^ 4) (hy : S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a)
    (hl : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordinateValuation (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ maxWronskianRatio D (S.w d) a := by
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hNDistinct : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have htargetInProof : S.finsuppStrictBound (B ^ 2) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have uniformPoints_2 : S.finsuppStrictBound (2 * y) < S.finsuppStrictBound (B ^ 2) := by
    rw [htargetInProof, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left hNDistinct h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ uniformPoints_2, htargetInProof]
  have hsdImpl : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (mapZeroZeroLtIffLt_3 S _ _ uniformPoints_2 d), Valuation.map_pow]
  have uniformPoints : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) := by
    rw [uniformPoints]
    exact hl
  have hLdNonneg : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : coordinateWronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (mapZeroZeroLtIffLt_3 S _ _ hl' d),
      Valuation.map_mul, hsdImpl]
  rw [← hLdNonneg]
  have hNdImpl : maxCoordinateValuation (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (coordinateWronskian D a i j) ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hNdImpl)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (coordinateWronskian D a i j) / maxCoordinateValuation (S.w d) a ^ 2
      ≤ maxWronskianRatio D (S.w d) a * maxCoordinateValuation (S.w d) a ^ 2 / maxCoordinateValuation (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = maxWronskianRatio D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ hNdImpl)

theorem powBoundInProof_1794 {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have hcoordEach_2 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hcoordEach_2 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (hcoordEach_2 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem powBoundInProof_1212 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (hd : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : maxWronskianRatio D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold xi2 at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have hz1Impl : S.w d (algebraMap K F z) = 1 := by
    have h8Impl : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd h8Impl (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (subMemSubmodule a (algebraMap K F z) q k) ≤
      max (S.w d (subMemSubmodule a (algebraMap K F z) q 0)) (S.w d (subMemSubmodule a (algebraMap K F z) q 1)) :=
    fun q k => maxBound_171 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have invPosCastPosLt := maxLeAntisymmEq (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, false) 2)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, false) 3)
  have hNonnegativeEqLeMaxRight := maxLeAntisymmEq (S.w d) a 2 3
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, true) 2)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have hNonnegativeEqKey_2 := maxLeAntisymmEq (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, false) 3)
  have hNonnegativeEqKey := maxLeAntisymmEq (S.w d) a 1 3
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (1, true) 3)
    (le_max_right _ _)
  have addIdentity_62 := maxLeAntisymmEq (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, false) 3)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, false) 2)
    (le_max_right _ _)
  have nonnegativeIdentity_3 := maxLeAntisymmEq (S.w d) a 2 1
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz1Impl] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = maxCoordinateValuation (S.w d) a → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    intro i hi
    by_contra h0
    obtain ⟨j0Impl, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.finsuppStrictBound (a k))
    have e0 : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a j0Impl) := hj0
    have hlt : S.finsuppStrictBound (a i) < S.finsuppStrictBound (a j0Impl) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)) h0
    have h3 := mapZeroZeroLtIffLt_3 S _ _ hlt d
    have h4 : S.w d (a j0Impl) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ j0Impl)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound a ^ 4 → S.finsuppStrictBound y ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = maxCoordinateValuation (S.w d) a →
      S.w d (a j) = maxCoordinateValuation (S.w d) a → S.w d e * S.w d B ^ 2 ≤ maxWronskianRatio D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => powBoundInProof_1740 S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.finsuppStrictBound (a i) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun i =>
    Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i)
  have hPowIdentity_775 : ∀ i j, S.finsuppStrictBound (a i ^ 4 * a j ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have modelInProof_4 : ∀ i, S.finsuppStrictBound (a i ^ 8) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have hPowIdentity_837 : S.finsuppStrictBound (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (modelInProof_4 1) (modelInProof_4 0)) (hPowIdentity_775 0 2)
  have hPowIdentity_794 : S.finsuppStrictBound (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (modelInProof_4 2) (modelInProof_4 0)) (hPowIdentity_775 0 1)
  have hInlIdentity_16 := key 0 1 (by decide) _ _ h1.1 (hPowIdentity_775 0 1) (by ring)
  have hIsAlgebraicIdentity_6 := key 0 2 (by decide) _ _ h1.2.1 (hPowIdentity_775 0 2) (by ring)
  have k12 := key 1 2 (by decide) _ _ h1.2.2 (hPowIdentity_775 1 2) (by ring)
  have hKeyIdentity_4 := key 0 3 (by decide) _ _ h1.2.2 (hPowIdentity_775 1 2) (by linear_combination hs.eq)
  have hFinrankIdentity_10 := key 1 3 (by decide) _ _ h1.2.1 hPowIdentity_837 (by linear_combination hs.eq)
  have hIsAlgebraicIdentity_3 := key 2 3 (by decide) _ _ h1.1 hPowIdentity_794 (by linear_combination hs.eq)
  have fin := powBoundInProof_1794 (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (maxWronskianRatio D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = maxCoordinateValuation (S.w d) a
  · by_cases t1 : S.w d (a 1) = maxCoordinateValuation (S.w d) a
    · by_cases t2 : S.w d (a 2) = maxCoordinateValuation (S.w d) a
      · exact fin (hInlIdentity_16 t0 t1) (hIsAlgebraicIdentity_6 t0 t2) (k12 t1 t2) hT
      · have t3Impl := hNonnegativeEqLeMaxRight.resolve_left t2
        exact fin (hInlIdentity_16 t0 t1) (hFinrankIdentity_10 t1 t3Impl) (hKeyIdentity_4 t0 t3Impl) hT
    · have t2 := nonnegativeIdentity_3.resolve_right t1
      have t3Impl := hNonnegativeEqKey.resolve_left t1
      exact fin (hIsAlgebraicIdentity_3 t2 t3Impl) (hIsAlgebraicIdentity_6 t0 t2) (hKeyIdentity_4 t0 t3Impl) hT
  · have t1 := invPosCastPosLt.resolve_left t0
    have t2 := hNonnegativeEqKey_2.resolve_left t0
    have t3Impl := addIdentity_62.resolve_left t0
    exact fin (hIsAlgebraicIdentity_3 t2 t3Impl) (hFinrankIdentity_10 t1 t3Impl) (k12 t1 t2) hT

theorem mapZeroZeroLtIffLt_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y : F} (h : S.finsuppStrictBound x < S.finsuppStrictBound y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.finsuppStrictBound x ≠ 0 := by simpa using hx
  have hSubtypeDistinct_2 : S.finsuppStrictBound y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : logLeNatAbs (S.finsuppStrictBound x) < logLeNatAbs (S.finsuppStrictBound y) := by
    have e := h
    rw [xEqHahnSeries hx0, xEqHahnSeries hSubtypeDistinct_2, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.hPrimrecSuccEqZero] at e
  rw [xEqHahnSeries hxd, xEqHahnSeries hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem valuationMapAddEqOfLtRightEq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {x y : F} (h : S.finsuppStrictBound (x - y) < S.finsuppStrictBound y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (mapZeroZeroLtIffLt_5 S h d)]

theorem algebraMapEqOne_12 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (c : K) (h : S.finsuppStrictBound (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine finitePlaceMaximalIdealInjEq (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.hPrimrecSuccEqZero]

theorem mulIdentity_1388 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X)
    (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (pairInProof_27 : ∀ i j, i ≠ j → max (S.finsuppStrictBound (a i)) (S.finsuppStrictBound (a j)) = maxCoordinateValuation S.finsuppStrictBound a)
    (hX : X = maxWronskianRatio D S.finsuppStrictBound a ^ 2) (hjm : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a)
    (hnuImpl : ∀ k, derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k a) ≤ S.finsuppStrictBound 2 * maxWronskianRatio D S.finsuppStrictBound a ^ 2)
    (h1 : S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (e : F) (he : S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a)
    (hK : ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a →
      ∀ d, S.w d (coordinateWronskian D a i j / (a i * a j)) ≤ maxWronskianRatio D S.finsuppStrictBound a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, hc2Impl, hR, hPc⟩ := hK
  have hai : ∀ k, S.finsuppStrictBound (a k) ≤ maxCoordinateValuation S.finsuppStrictBound a := fun k =>
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    intro h0
    have h00Impl := hai 0
    rw [h0] at h00Impl
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h00Impl zero_le))
  have h2 : S.finsuppStrictBound (2 : F) < 1 := by simpa using S.small
  have extInProof_11 : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hNDistinct : 0 < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.finsuppStrictBound (a k ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have h8Impl : ∀ k l, S.finsuppStrictBound (a k ^ 4 * a l ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := fun k l =>
    calc S.finsuppStrictBound (a k ^ 4 * a l ^ 4) = S.finsuppStrictBound (a k ^ 4) * S.finsuppStrictBound (a l ^ 4) := map_mul _ _ _
      _ ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by rw [← pow_add]
  have hSBound_4 : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.finsuppStrictBound (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact h8Impl _ _
    have hsq : S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (maxCoordinateValuation S.finsuppStrictBound a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl hu
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have hsmImpl : ∀ t, S.finsuppStrictBound t ≤ maxCoordinateValuation S.finsuppStrictBound a ^ 4 →
      S.finsuppStrictBound (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hSBound_4 (by
      rw [map_mul]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_le_mul' le_rfl ht
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 4 := mul_lt_of_lt_one_left extInProof_11 h2))
  have hwc := algebraMapEqOne_12 S c hc1
  have hc' : S.finsuppStrictBound (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, hc2Impl]
  have hNatDegreeLeN : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.finsuppStrictBound (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [valuationMapAddEqOfLtRightEq S h d, map_mul, hwc, one_mul]
  have hNatDegreeLeN_2 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.finsuppStrictBound (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [valuationMapAddEqOfLtRightEq S h d, map_mul, algebraMapEqOne_12 S _ hc', one_mul]
  have hAddNeZero_2 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact hsmImpl _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d, hNatDegreeLeN_2]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact hsmImpl _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.finsuppStrictBound ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact hsmImpl _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [valuationMapAddEqOfLtRightEq S h d, hNatDegreeLeN]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact hNatDegreeLeN d | exact rfl | exact hNatDegreeLeN_2 d | exact hAddNeZero_2 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (hNatDegreeLeN d) | exact hsym _ _ d | exact (hsym _ _ d).trans (hNatDegreeLeN_2 d)
      | exact (hsym _ _ d).trans (hAddNeZero_2 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.finsuppStrictBound ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.finsuppStrictBound (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.finsuppStrictBound 2 * maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_le_mul' le_rfl (h8Impl i j)
        _ < maxCoordinateValuation S.finsuppStrictBound a ^ 8 := mul_lt_of_lt_one_left hNDistinct h2
    exact valuationMapAddEqOfLtRightEq S h d
  have hE : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by rw [map_mul, hy, he.1]
  have hla : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [valuationMapAddEqOfLtRightEq S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, hNatDegreeLeN d, hNatDegreeLeN_2 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end NoncongruentCase

theorem algebraMapIdentity_579 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a) :
    (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a) := by
  have hN : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := by
    have h0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
      Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨pairInProof_27, hX, hjm, hnuImpl⟩ := NoncongruentCase.maxEqDerivative arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
  have key : (S.finsuppStrictBound (a 0 ^ 4 - a 1 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧ S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound (a 1 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧ ∃ e : F, S.finsuppStrictBound e * maxCoordinateValuation S.finsuppStrictBound a ^ 8 = maxWronskianRatio D S.finsuppStrictBound a ∧ ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a →
      S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a i ^ 8 + a j ^ 8) = maxCoordinateValuation S.finsuppStrictBound a ^ 8 ∧
        S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < maxWronskianRatio D S.finsuppStrictBound a := by
    by_cases hallImpl : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a
    · have detFinThree_14 := NoncongruentCase.powStrictBound_84 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
      have hr3Impl := NoncongruentCase.powStrictBound_114 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl
      obtain ⟨hP, hR⟩ := NoncongruentCase.powIdentity_721 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl
      have hQ := NoncongruentCase.powIdentity_710 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl
      exact ⟨⟨hP, hR, hQ⟩, NoncongruentCase.powIdentity_1076 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hallImpl detFinThree_14 hr3Impl ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.finsuppStrictBound (a k) < maxCoordinateValuation S.finsuppStrictBound a := by
        push_neg at hallImpl
        obtain ⟨k, hk⟩ := hallImpl
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := NoncongruentCase.powIdentity_607 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hk
      exact ⟨h1, NoncongruentCase.powIdentity_514 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have hstr := he.2
  have hT : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr ht.1.1
  have extInProof_11 : maxCoordinateValuation S.finsuppStrictBound a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.1, h, map_zero])
  have hR0Impl : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.2.1, h, map_zero])
  have hAevalGtElim : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => extInProof_11 (by rw [← h1.2.2, h, map_zero])
  have hE0NeProdNeZeroIff : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have hDetIdentityDistinct : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hE0NeProdNeZeroIff) hP0) (pow_ne_zero _ hR0Impl)) hAevalGtElim
  have hPolynomialIdentity_30 : S.finsuppStrictBound (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have differentiableAtInProof_33 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases lamInProof_83 : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
    · exact NoncongruentCase.powBoundInProof_1355 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83
    · by_cases h2InProof_3 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
      · exact NoncongruentCase.powBoundInProof_1780 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83 h2InProof_3
      · exact NoncongruentCase.powBoundInProof_1212 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he d lamInProof_83 h2InProof_3
  have emptyInProof_10 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    yIdentity_95 S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using hDetIdentityDistinct)
      (fun d => (differentiableAtInProof_33 d).2) (fun d => by rw [S.size, hPolynomialIdentity_30]) _ hDetIdentityDistinct (by rw [hPolynomialIdentity_30]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff hR0Impl hDetIdentityDistinct]
      ring
    rw [eq, map_div₀, emptyInProof_10 d, div_le_one₀ hClosedBallMembership]
    exact (differentiableAtInProof_33 d).1
  have hK := algebraMapIdentity_362 S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := NoncongruentCase.mulIdentity_1388 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO pairInProof_27 hX hjm hnuImpl h1 e he hK emptyInProof_10
  refine ⟨hK, algebraMapIdentity_553 S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := hstr i j hij hi hj
  have hvImpl : S.finsuppStrictBound (e * (a i ^ 8 + a j ^ 8)) = maxWronskianRatio D S.finsuppStrictBound a := by rw [map_mul, hu, he0]
  have eq : coordinateWronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (coordinateWronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [hvImpl]; exact hl), hvImpl]

theorem primrecSuccIff_22 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem mapZeroAbsurdLt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hgh : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have hDegIdentity_2 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr hDegIdentity_2
  have hValuationIdentity_4 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_19 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hValuationDistinct_20 : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (primrecSuccIff_22 hValuationDistinct_19 hValuationDistinct_20).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (primrecSuccIff_22 hValuationIdentity_4 hDegIdentity_2).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem algebraMapEqOne_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) (hc : S.finsuppStrictBound (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine finitePlaceMaximalIdealInjEq ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [primrecSucc]
    rfl

theorem oneIdentity_382 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h8Impl : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem valuationMapSubEqOfLtLeft {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have e3Impl : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at e3Impl
  exact lt_irrefl _ e3Impl

theorem powIdentity_840 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have hT2Impl : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hT2Impl h2
  have hs2Impl : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left hT2Impl h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs2Impl, hsq]

theorem finCasesSimpAll (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (powerSeries : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (T2Impl : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (hLtInProof_18 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (hLtInProof_23 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (hLtInProof_17 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have analyticAtInProof := hle 0
  have l1 := hle 1
  have l2Impl := hle 2
  have expLeNorm := hle 3
  clear hle
  rcases analyticAtInProof.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases l2Impl.lt_or_eq with h2 | h2 <;> rcases expLeNorm.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem valuationMapSubSwap {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have subNeZero : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have e12Impl : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have subNeZero_2 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have powerSeries : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, e12Impl]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 1) (q := b 0) (r := b 2) (by rw [subNeZero]) hq hr
  have T2Impl : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    valuationMapSubEqOfLtLeft v (p := b 2) (q := b 0) (r := b 1) (by rw [subNeZero_2, h1]) hq hr
  have hPowIdentity_548 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨g0Impl, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (hPowIdentity_548 1 3 g1) (hPowIdentity_548 2 3 g2))
      (hPowIdentity_548 0 3 g0Impl)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have hLtInProof_18 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨g0Impl, g1, g2, continuousLinearMapInProof⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g0Impl]; exact g2), g0Impl]
    have := (powIdentity_840 v h2 hB g0Impl g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 continuousLinearMapInProof).1)
  have hLtInProof_23 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨g0Impl, g2, g1, continuousLinearMapInProof⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g0Impl]; exact g1), g0Impl]
    have := (powIdentity_840 v h2 hB g0Impl g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 continuousLinearMapInProof).1)
  have hLtInProof_17 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, g0Impl, continuousLinearMapInProof⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact g0Impl), g1]
    have := (powIdentity_840 v h2 hB g2 g1 (h3.trans (subNeZero.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 g0Impl continuousLinearMapInProof).2)
  exact finCasesSimpAll (fun k => v (b k)) B hle hex powerSeries T1 T2Impl U hLtInProof_18 hLtInProof_23 hLtInProof_17 i j hij hi hj

theorem unfoldLeAntisymmEq_12 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    maxCoordinateValuation v b = maxCoordinateValuation v a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem oneStrictBound_36 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : maxCoordinateValuation v b = maxCoordinateValuation v a) (ha : maxCoordinateValuation v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < maxCoordinateValuation v a → v (a j) < maxCoordinateValuation v a → False) : ¬ firstPairValuationRatio v b < 1 := by
  intro h
  unfold firstPairValuationRatio at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem algebraMapLtOne_39 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4)) :
    ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, hc2Impl, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := mapZeroAbsurdLt S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have hZBound_5 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := oneIdentity_382 _ hZBound_5
  have hcvImpl : S.w d (algebraMap K F c) = 1 := algebraMapEqOne_11 S d c hc1
  have hSumEqMvPolynomial : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact algebraMapEqOne_11 S d _ (by rw [map_sub, map_one]; exact hc2Impl)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := mapZeroAbsurdLt S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hcvImpl, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have e3Impl : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, hSumEqMvPolynomial, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ maxCoordinateValuation (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : maxCoordinateValuation (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < maxCoordinateValuation (S.w d) a → S.w d (a j) < maxCoordinateValuation (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine valuationMapSubSwap (S.w d) (fun k => a k ^ 4) (maxCoordinateValuation (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 e3Impl i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : maxCoordinateValuation (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact oneStrictBound_36 _ a _ 0 1 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) hnA hno
  · exact oneStrictBound_36 _ a _ 2 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 0 2 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 1 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 0 3 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact oneStrictBound_36 _ a _ 2 1 (by decide) (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ])
      (unfoldLeAntisymmEq_12 _ a _
        (fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem withZeroCoeLtCoeLt_4 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem withZeroCoeLtCoeLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : primrecSucc γ = 0)
    (ho' : primrecSucc γ' = 0) (hlt : γ < γ') : logLeNatAbs γ < logLeNatAbs γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem algebraMapIdentity_302 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact finitePlaceMaximalIdealInjEq (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.hPrimrecSuccEqZero])

theorem mapZeroZeroLtIffLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {x y : F}
    (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply withZeroCoeLtCoeLt_4 (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact withZeroCoeLtCoeLt (by simpa using hx) (by simpa using hy) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h

theorem oneIdentity_378 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h8Impl : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem mulIdentity_922 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, subMemSubmodule a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem bijectiveIdentity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (subMemSubmodule a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) k l) = w (coordinateWronskian D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := mulIdentity_922 a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact oneIdentity_378 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : coordinateWronskian D (subMemSubmodule a (algebraMap K F z) q) k l = u k * u l * coordinateWronskian D a (σ k) (σ l) := by
    simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem unfoldLeAntisymmEq_21 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    maxCoordinateValuation w b = maxCoordinateValuation w a := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem unfoldDivLtOneEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : maxCoordinateValuation w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ firstPairValuationRatio w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold firstPairValuationRatio at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem finCasesTautoNe {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (e3Impl : P 0 ∨ P 3) (e4 : P 2 ∨ P 3) (e5 : P 1 ∨ P 3) (e6 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l existsDenCast
  fin_cases k <;> fin_cases l <;> simp at existsDenCast ⊢ <;> tauto

theorem mulIdentity_1072 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (hNeInProof : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a)
    (hl : S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a) :
    S.w d (coordinateWronskian D a i j) = maxWronskianRatio D S.finsuppStrictBound a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := mapZeroZeroLtIffLt S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, algebraMapIdentity_302, hκ] at h3
  have e : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (hNeInProof i) (hNeInProof j))).symm
  rw [e, map_mul, h3, map_mul]

theorem algebraMapInProof_127 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a))
    (hF : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := by
  intro d q0 hR0Impl
  have hNeInProof : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ maxCoordinateValuation (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact hNeInProof 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.finsuppStrictBound (a k) ≠ maxCoordinateValuation S.finsuppStrictBound a → S.w d (a k) ≠ maxCoordinateValuation (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have h1 : S.finsuppStrictBound (a k) < S.finsuppStrictBound (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ k)) hk
    have h2 := mapZeroZeroLtIffLt S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (subMemSubmodule a (algebraMap K F z) q 0) = maxCoordinateValuation (S.w d) a ∨
      S.w d (subMemSubmodule a (algebraMap K F z) q 1) = maxCoordinateValuation (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := bijectiveIdentity_2 D (S.w d) a z hz q
    have hnA := unfoldLeAntisymmEq_21 (S.w d) a _ σ hσ hwb
    refine unfoldDivLtOneEq (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have hIntermediateFieldIdentity_6 : S.w d (algebraMap K F z) = 1 :=
    oneIdentity_378 _ (by rw [← map_pow, hz, map_neg, map_one])
  have hDetFinThree_12 : ∀ k l, k ≠ l → S.w d (a k) = maxCoordinateValuation (S.w d) a ∨ S.w d (a l) = maxCoordinateValuation (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have e3Impl := hG (2, false)
    have e4 := hG (0, true)
    have e5 := hG (1, true)
    have e6 := hG (2, true)
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hIntermediateFieldIdentity_6] at e1 e2 e3Impl e4 e5 e6
    exact finCasesTautoNe (P := fun i => S.w d (a i) = maxCoordinateValuation (S.w d) a) e1 e2 e3Impl e4 e5 e6
  have hgood : ∀ i j, i ≠ j → S.w d (a i) = maxCoordinateValuation (S.w d) a → S.w d (a j) = maxCoordinateValuation (S.w d) a →
      maxWronskianRatio D S.finsuppStrictBound a * maxCoordinateValuation (S.w d) a ^ 2 ≤ S.w d (coordinateWronskian D a i j) := by
    intro i j hij hi hj
    have hi0Impl : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij hi0Impl hj0
    rw [mulIdentity_1072 S d a hNeInProof i j κ hκ hl, hi, hj, sq]
  have SubmoduleCardCondition_3 : ∀ q, maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, hplImpl⟩ := bijectiveIdentity_2 D (S.w d) a z hz q
    have hnA := unfoldLeAntisymmEq_21 (S.w d) a _ σ hσ hwb
    have hnn : pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) =
        max (S.w d (coordinateWronskian D a (σ 0) (σ 1))) (S.w d (coordinateWronskian D a (σ 2) (σ 3))) / maxCoordinateValuation (S.w d) a ^ 2 := by
      unfold pairedWronskianRatio
      rw [hnA, hplImpl, hplImpl]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases h01Impl : S.w d (a (σ 0)) = maxCoordinateValuation (S.w d) a ∧ S.w d (a (σ 1)) = maxCoordinateValuation (S.w d) a
    · exact le_trans (hgood _ _ (hσ.1.ne (by decide)) h01Impl.1 h01Impl.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = maxCoordinateValuation (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = maxCoordinateValuation (S.w d) a
        · exact ⟨σ 1, fun h => h01Impl ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (hDetFinThree_12 x (σ 2) hx2).resolve_left hx
      have h3 := (hDetFinThree_12 x (σ 3) hx3).resolve_left hx
      exact le_trans (hgood _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) := ⟨q0, hR0Impl⟩
  have hq := h.choose_spec
  set b := subMemSubmodule a (algebraMap K F z) h.choose with hBEqMatrix
  have hxi : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) b := by
    unfold xi2
    rw [dif_pos h]
  unfold ToMultisetCondition at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : pairedWronskianRatio D (S.w d) b < maxWronskianRatio D (S.w d) b := hq.2.2.1
  have hz2 : (pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) b := by
    unfold maxNonnegative_3
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hbdImpl : maxNonnegative_3 D (S.w d) (S.δ d) b ≤ maxWronskianRatio D S.finsuppStrictBound a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := SubmoduleCardCondition_3 h.choose
  have hpos : 0 < maxWronskianRatio D S.finsuppStrictBound a := zero_lt_iff.mpr hValueNeZero_27
  have hm : maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a < pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b :=
    calc maxWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a ≤ pairedWronskianRatio D (S.w d) b * maxWronskianRatio D S.finsuppStrictBound a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < pairedWronskianRatio D (S.w d) b * maxWronskianRatio D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have hm2Impl := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at hm2Impl
  exact absurd (lt_of_lt_of_le hm2Impl (le_trans hz2 hbdImpl)) (lt_irrefl _)

theorem toLexPrimrecSuccLe {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem ltOfNotGeAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (toLexPrimrecSuccLe h' h hle) (not_le.mpr hl)

theorem valuationNeZeroIffLe_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.finsuppStrictBound g ≤ S.finsuppStrictBound h := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) ≤ logLeNatAbs (S.finsuppStrictBound h) := by
    rw [← S.size d g, ← S.size d h]
    exact toLexPrimrecSuccLe ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (ltOfNotGeAbsurdLt hg0 listHeightLog hl).le
  · exact (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])).le

theorem valuationNeZeroIffLt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have listHeightLog : S.finsuppStrictBound h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs (S.finsuppStrictBound h) := by
    rcases (toLexPrimrecSuccLe hg0 listHeightLog hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (finitePlaceMaximalIdealInjEq hg0 listHeightLog hl (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])) hlt.ne
  apply ltOfNotGeAbsurdLt ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem leAntisymmLeSupEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a) : S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply valuationNeZeroIffLe_2 S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem leSupMemUnivEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : maxCoordinateValuation w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = maxCoordinateValuation w a ∨ w (a j) = maxCoordinateValuation w a := by
  have hi : w (a i) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ maxCoordinateValuation w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem maxBound_95 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ firstPairValuationRatio w a < 1) : maxCoordinateValuation w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < maxCoordinateValuation w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold firstPairValuationRatio at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem supLeFinCasesLe {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a ≤ maxCoordinateValuation w (existsFrameFlat a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = existsFrameFlat a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (existsFrameFlat a k)) (Finset.mem_univ _)

theorem powBoundInProof_1783 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hK : ∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = maxCoordinateValuation (S.w d) a)
    (hj : S.w d (a j) = maxCoordinateValuation (S.w d) a) : X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (leAntisymmLeSupEq_5 S d a ha i hi) (leAntisymmLeSupEq_5 S d a ha j hj)
  by_cases hValueNonneg_22 : algebraMap K F κ = 0
  · rw [← hκ, hValueNonneg_22, map_zero]
    exact zero_le
  have hAlgebraMapIdentity_80 : S.w d (algebraMap K F κ) = S.finsuppStrictBound (algebraMap K F κ) :=
    finitePlaceMaximalIdealInjEq ((Valuation.ne_zero_iff _).mpr hValueNonneg_22) ((Valuation.ne_zero_iff _).mpr hValueNonneg_22)
      (S.size d _) (by rw [S.const, S.hPrimrecSuccEqZero])
  have hwr : S.w d (coordinateWronskian D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hValueNonneg_22)
    · exact valuationNeZeroIffLt S d hz hValueNonneg_22 (by rw [hκ]; exact hr)
  have hplImpl : coordinateWronskian D a i j = coordinateWronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : maxCoordinateValuation (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← hAlgebraMapIdentity_80, ← hwr]
  unfold maxWronskianRatio
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (coordinateWronskian D a i j / (a i * a j)) * maxCoordinateValuation (S.w d) a ^ 2 = S.w d (coordinateWronskian D a i j) := by
        rw [hplImpl, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem powBoundInProof_1824 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (ho : PostCarrier D S.finsuppStrictBound S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (hB : X ^ 2 = maxWronskianRatio D S.finsuppStrictBound a ^ 4)
    (hO : ¬ ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a)
    (hK : (∃ c : K, S.finsuppStrictBound (algebraMap K F c) = 1 ∧ S.finsuppStrictBound (algebraMap K F c - 1) = 1 ∧
      S.finsuppStrictBound (a 0 ^ 4 - a 2 ^ 4) = maxCoordinateValuation S.finsuppStrictBound a ^ 4 ∧
      S.finsuppStrictBound ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < maxCoordinateValuation S.finsuppStrictBound a ^ 4) ∧
    (∀ i j, i ≠ j → S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a → S.finsuppStrictBound (a j) = maxCoordinateValuation S.finsuppStrictBound a → ∃ κ : K,
      S.finsuppStrictBound (algebraMap K F κ) = maxWronskianRatio D S.finsuppStrictBound a ∧
      S.finsuppStrictBound (coordinateWronskian D a i j / (a i * a j) - algebraMap K F κ) < maxWronskianRatio D S.finsuppStrictBound a))
    (hF : ∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : subMemSubmodule a (algebraMap K F z) (0, false) = a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have e1 : subMemSubmodule a (algebraMap K F z) (0, true) = existsFrameFlat a := by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  have h01Impl := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at h01Impl
  rw [e1] at h23
  have hPowEqBy_30 := leSupMemUnivEq (S.w d) a 0 1 (maxBound_95 (S.w d) a (ha 0) h01Impl)
  have hMaxEqBy_13 : S.w d (a 2) = maxCoordinateValuation (S.w d) a ∨ S.w d (a 3) = maxCoordinateValuation (S.w d) a := by
    apply leSupMemUnivEq (S.w d) a 2 3
    exact le_trans (supLeFinCasesLe (S.w d) a)
      (maxBound_95 (S.w d) (existsFrameFlat a) (ha 2) h23)
  have st := powBoundInProof_1783 S a X ha hB hK.2 d
  rcases hPowEqBy_30 with h0 | h0 <;> rcases hMaxEqBy_13 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end finiteTypeSubalgebra

theorem finiteTypeSubalgebra : submoduleInProof_22 SubalgebraPrimeSpectrumCondition_2 := by
  intro arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := finiteTypeSubalgebra.algebraMapLtOne_36 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho
  have hB := finiteTypeSubalgebra.powIdentity_784 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ maxWronskianRatio D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.finsuppStrictBound (a i - a j) < maxCoordinateValuation S.finsuppStrictBound a
    · have hC := finiteTypeSubalgebra.algebraMapLtOne_46 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      have hD := finiteTypeSubalgebra.algebraMapLePow_11 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := finiteTypeSubalgebra.algebraMapIdentity_579 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO
      have hF := finiteTypeSubalgebra.algebraMapLtOne_39 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hO hK.1
      have hG := finiteTypeSubalgebra.algebraMapInProof_127 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hK hF
      have hH := finiteTypeSubalgebra.powBoundInProof_1824 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine finiteTypeSubalgebra.neron S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold xi2
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end Arithmetic.FourTermEighthPowers
