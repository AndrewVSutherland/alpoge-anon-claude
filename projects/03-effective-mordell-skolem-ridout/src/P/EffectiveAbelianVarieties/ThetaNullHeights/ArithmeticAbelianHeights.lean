import P.EffectiveAbelianVarieties.ThetaNullHeights.EvalCexp
import P.EffectiveAbelianVarieties.ThetaNullHeights.ExistsNullCondition

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.EquivPermCondition_5
open ThetaCharacteristics.K ExplicitAbelianVarieties Matrix Complex MvPolynomial Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : SymMapSymSymMapData (Fin g)} {κ : ℂ}

def termInProof_7 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (mvPolynomialPolynomial_4 a l ⬝ᵥ z)) * term Ω a l

theorem intermediateFieldEqTerm_2 (h : Ω.IsSymm) (c a : V (Fin g)) :
    algebraicIndependentEqZero 1 c (intermediateFieldInProof Ω) a = ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) * termInProof_7 Ω c (mapsToIdentity Ω a) := by
  rw [algebraicIndependentEqZero, ofReal_one, one_mul, ← intermediateFieldIdentity_3 h, elimIdentity_2, termInProof_7, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [symEqTerm h c a l]

theorem prodCexpEqProd (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : toLexInProof (Fin g) M) :
    prodCexp s M Ω z b = phaseInProof_2 b * ∑' l, prodInProof s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z)) * term Ω (mvPolynomialEqAeval b) l) := by
  rw [prodCexp, prodCexp_2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l := by
    funext j; simp [mvPolynomialPolynomial_4, mvPolynomialEqAeval]
  have k : 2 * (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      ofRealIdentity (mvPolynomialEqAeval b).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2 + (fun i => 2 * (l i : ℂ) + (mvPolynomialEqAeval b).1 i) ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2 := by
    simp only [dotProduct, mvPolynomialPolynomial_4, ofRealIdentity, mvPolynomialEqAeval, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ z + mvPolynomialPolynomial_4 (mvPolynomialEqAeval b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [cexpInProof]
  rw [e, phaseInProof_2, term, ← addEqMul_2, mul_left_comm, ← addEqMul_2, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem prodCexpEqTerm (z : Fin g → ℂ) (b : toLexInProof (Fin g) M) :
    prodCexp 0 M Ω z b = phaseInProof_2 b * termInProof_7 Ω (mvPolynomialEqAeval b) z := by
  rw [prodCexpEqProd, termInProof_7]
  simp [prodInProof]

theorem prodCexpEqMul (j : Fin g) (b : toLexInProof (Fin g) M) :
    prodCexp {j} M Ω 0 b = phaseInProof_2 b * supportMemIdeal Ω (mvPolynomialEqAeval b) (some j) := by
  rw [prodCexpEqProd, elimIdentity_2]
  congr 1
  refine tsum_congr fun l => ?_
  simp [prodInProof, mvPolynomialPolynomial_4, mvPolynomialEqAeval, oneIdentity_14]

theorem addEqSym_4 (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    supportMemIdeal Ω (a + weierstrassPIdentity l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (weierstrassPIdentity l)) * supportMemIdeal Ω a j := by
  rw [elimIdentity_2, elimIdentity_2, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (mvPolynomialPolynomial_4 a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : mvPolynomialPolynomial_4 (a + weierstrassPIdentity l) n = mvPolynomialPolynomial_4 a (n + l.1) := by
    funext i; simp [mvPolynomialPolynomial_4, weierstrassPIdentity]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + weierstrassPIdentity l).1 i) ⬝ᵥ ofRealIdentity (a + weierstrassPIdentity l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (weierstrassPIdentity l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ ofRealIdentity a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, ofRealIdentity, weierstrassPIdentity, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← addEqMul_2, ← add_assoc, addEqMul_2 _ (2 * _),
    mulEqOne_10, mul_one, add_left_comm]

theorem intermediateFieldEqSym_4 (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    algebraicIndependentEqZero 1 (c + weierstrassPIdentity l) (intermediateFieldInProof W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (weierstrassPIdentity l)) * algebraicIndependentEqZero 1 c (intermediateFieldInProof W) a := by
  have e := addEqSym_5 (Ω := W) (a + c) l none
  rw [elimIdentityEq h, elimIdentityEq h] at e
  rw [algebraicIndependentEqZero, algebraicIndependentEqZero, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← SpanBoundArithmeticActionCondition.addEqMul, ← SpanBoundArithmeticActionCondition.addEqMul]
  congr 2
  rw [SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_8, SpanBoundArithmeticActionCondition.symIdentity_4 (weierstrassPIdentity l) a]
  push_cast
  ring

theorem existsPhaseSym (T : SymMapSymSymMapData (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : PhaseSurjectiveSurjectivePhaseData g M) (l : toLexInProof (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (mvPolynomialEqAeval b) + nNeValuation 2 T.mulMemOfReal = mvPolynomialEqAeval (s.map b) + weierstrassPIdentity (l b) ∧
      s.phase b = phaseInProof_2 b * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map (mvPolynomialEqAeval b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (mvPolynomialEqAeval (s.map b)) (weierstrassPIdentity (l b))) / phaseInProof_2 (s.map b)) ∧
      ∀ b, ArithmeticActionToGrpCondition (M / 2) (mvPolynomialEqAeval b) 0 → ArithmeticActionToGrpCondition (M / 2) (mvPolynomialEqAeval (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.phaseEqSym
  have h₁ (b : toLexInProof (Fin g) M) : ∃ (b' : toLexInProof (Fin g) M) (l : _), γ.map (mvPolynomialEqAeval b) = mvPolynomialEqAeval b' + weierstrassPIdentity l := by
    obtain ⟨b', l, e⟩ := (((γ.hIff M _ _).2 (actionInProof_5 hM dvd_rfl b)).trans
      (γ.map_zero.mvPolynomialCastNeZero h₂ hM)).cDistinct hM
    exact ⟨b', l, by simpa [nNeValuation, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : ArithmeticActionToGrpCondition 1 (γ.map (mvPolynomialEqAeval b)) (mvPolynomialEqAeval (σ b)) := ⟨l b, by simp [hσ, nNeValuation]⟩
  refine ⟨⟨σ, fun b => phaseInProof_2 b * γ.phase (mvPolynomialEqAeval b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (mvPolynomialEqAeval (σ b)) (weierstrassPIdentity (l b))) /
    phaseInProof_2 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.existsEquivApplySymmApply hM h₂ (actionInProof_5 hM dvd_rfl b)
    exact ⟨b', bIdentity_13 ((h₃ b').symm.trans e)⟩
  · have k (b : toLexInProof (Fin g) M) : phaseInProof_2 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, powEqOne_2, one_pow]
    have k' : γ.phase (mvPolynomialEqAeval b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, SpanBoundArithmeticActionCondition.wittVectorIdentity, ← nNeValuation, γ.powEqOne M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, symEqOne hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.hIff 4 _ _).1 (hq.trans (γ.map_zero.mvPolynomialCastNeZero (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.actionInProof two_ne_zero (one_dvd 2)).trans ((γ.hIff 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.actionInProof hM2 (one_dvd _)).trans
      (((γ.hIff (M / 2) _ _).2 hb).trans (γ.map_zero.mvPolynomialCastNeZero hE hM2))

theorem evenIff (hM : 0 < M) (h₂ : 2 ∣ M) (b : toLexInProof (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ ArithmeticActionToGrpCondition (M / 2) (mvPolynomialEqAeval b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using e _ (h j).1
    · simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [mvPolynomialEqAeval, nNeValuation, weierstrassPIdentity] using congrFun (congrArg Prod.snd hl) j)⟩

def arithmeticAbelianHeights_329 (T : SymMapSymSymMapData (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  ofRealIdentity (T.map a).1 ⬝ᵥ mapsToIdentity W (T.map a) - ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a

theorem dotProductMulVecSubDotProductEq (mvPowerSeriesPderiv : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) {a a' : V (Fin g)} (ha : mapsToIdentity Ω a' = I • mapsToIdentity Ω a) :
    arithmeticAbelianHeights_329 T Ω W a' = -arithmeticAbelianHeights_329 T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => ofRealIdentity (T.map x).1 ⬝ᵥ mapsToIdentity W (T.map y) - ofRealIdentity x.1 ⬝ᵥ mapsToIdentity Ω y
  have hβ (x y : V (Fin g)) : β x y = (ofRealIdentity (T.map x).1 ᵥ* A - ofRealIdentity x.1) ⬝ᵥ mapsToIdentity Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [symIdentity_19 hW (T.map x) (T.map y), symIdentity_19 mvPowerSeriesPderiv x y, T.sym_map]
    ring
  calc arithmeticAbelianHeights_329 T Ω W a' = β a' a' := rfl
    _ = (ofRealIdentity (T.map a').1 ᵥ* A - ofRealIdentity a'.1) ⬝ᵥ (I • mapsToIdentity Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((ofRealIdentity (T.map a).1 ᵥ* A - ofRealIdentity a.1) ⬝ᵥ (I • mapsToIdentity Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -arithmeticAbelianHeights_329 T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section NodeInterpolation
variable {s : PhaseSurjectiveSurjectivePhaseData g M} {l : toLexInProof (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (mvPolynomialEqAeval b) + nNeValuation 2 T.mulMemOfReal = mvPolynomialEqAeval (s.map b) + weierstrassPIdentity (l b) ∧
      s.phase b = phaseInProof_2 b * ex (sym (nNeValuation 2 T.mulMemOfReal) (T.map (mvPolynomialEqAeval b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (mvPolynomialEqAeval (s.map b)) (weierstrassPIdentity (l b))) / phaseInProof_2 (s.map b))
include hs

theorem prodCexpEqPhase_3 (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) (a : V (Fin g)) (b : toLexInProof (Fin g) M) :
    prodCexp 0 M Ω (mapsToIdentity Ω a) b =
      κ * s.phase b * ex (arithmeticAbelianHeights_329 T Ω W a) * prodCexp 0 M W (mapsToIdentity W (T.map a)) (s.map b) := by
  have e := h.trdegIdentity (mvPolynomialEqAeval b) a
  rw [(hs b).1, intermediateFieldEqSym_4 hW.1, intermediateFieldEqTerm_2 hW.1, intermediateFieldEqTerm_2 mvPowerSeriesPderiv.1] at e
  have hq : ex (arithmeticAbelianHeights_329 T Ω W a) * ex (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a) = ex (ofRealIdentity (T.map a).1 ⬝ᵥ mapsToIdentity W (T.map a)) := by
    rw [← addEqMul_2, arithmeticAbelianHeights_329, sub_add_cancel]
  rw [← hq] at e
  have n0 : phaseInProof_2 (s.map b) ≠ 0 := SpanBoundArithmeticActionCondition.valueNeZero _
  rw [prodCexpEqTerm, prodCexpEqTerm, (hs b).2]
  apply mul_left_cancel₀ (valueNeZero_7 (ofRealIdentity a.1 ⬝ᵥ mapsToIdentity Ω a))
  field_simp
  linear_combination (phaseInProof_2 b) * e

theorem nullIdentity_3 (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) (b : toLexInProof (Fin g) M) :
    expInProof M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : mapsToIdentity X (0 : V (Fin g)) = 0 := by
    funext i; simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct]
  have e := prodCexpEqPhase_3 hs h mvPowerSeriesPderiv hW 0 b
  rw [map_zero, p0, p0, arithmeticAbelianHeights_329, map_zero, p0, p0, dotProduct_zero, sub_zero, oneIdentity_14,
    mul_one] at e
  rw [expInProof, tsumCongrMultisetEq, e, PhaseSurjectiveSurjectivePhaseData.null, expInProof,
    tsumCongrMultisetEq]
  ring

theorem prodCexpEqPhase (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) (e : toLexInProof (Fin g) M) (j : Fin g) :
    prodCexp {j} M Ω 0 e = κ * s.phase e * ∑ i, prodCexp {i} M W 0 (s.map e) * A i j := by
  have n0 : phaseInProof_2 (s.map e) ≠ 0 := SpanBoundArithmeticActionCondition.valueNeZero _
  rw [prodCexpEqMul, h.symIdentity_33 mvPowerSeriesPderiv hW hA, (hs e).1]
  simp only [addEqSym_4, prodCexpEqMul, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem prodCexpEqPhase_2 (h : T.MatrixDetCondition_2 Ω W κ) (mvPowerSeriesPderiv : subringMvPolynomial Ω) (hW : subringMvPolynomial W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, mapsToIdentity W (T.map a) = A *ᵥ mapsToIdentity Ω a) (c : toLexInProof (Fin g) M × toLexInProof (Fin g) M) (z : Fin g → ℂ) :
    prodCexp 0 M Ω z c.1 * prodCexp 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (prodCexp 0 M W (A *ᵥ z) (s.map c.1) * prodCexp 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := mvPowerSeriesPderiv.algebraMapEqAeval
  obtain ⟨a, rfl⟩ : ∃ a, mapsToIdentity Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', mapsToIdentity Ω a' = I • mapsToIdentity Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := prodCexpEqPhase_3 hs h mvPowerSeriesPderiv hW a c.1
  have e2 := prodCexpEqPhase_3 hs h mvPowerSeriesPderiv hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (arithmeticAbelianHeights_329 T Ω W a) * ex (arithmeticAbelianHeights_329 T Ω W a') = 1 := by
    rw [dotProductMulVecSubDotProductEq mvPowerSeriesPderiv.1 hW.1 hA ha', ← addEqMul_2, add_neg_cancel, oneIdentity_14]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * prodCexp 0 M W (A *ᵥ mapsToIdentity Ω a) (s.map c.1) *
    prodCexp 0 M W (I • (A *ᵥ mapsToIdentity Ω a)) (s.map c.2)) * k

end NodeInterpolation

end Arithmetic.AbelianHeights.ThetaNullHeight.EquivPermCondition_5
