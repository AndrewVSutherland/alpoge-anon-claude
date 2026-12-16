import P.VojtaSharpForm.GermDepthBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Variety
open AbcStatement (tower)

namespace TowerConditionArithmeticCondition

theorem exceptionalInProof {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem sizeBound_3 (L : ℕ) : L ≤ size L :=
  (Nat.lt_two_pow_self (n := L)).le.trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self (n := L)).le)

theorem isTranscendenceBasisInProof_2 {K ι : Type} [Field K] [CharZero K] {τ : ι → K}
    (hτ : AlgebraicIndependent ℚ τ) (h : ∀ f, ∃ g, AlgOfSize g τ f) :
    IsTranscendenceBasis ℚ τ := by
  refine hτ.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun f => ?_⟩
  obtain ⟨g, H, hH, -, hz⟩ := h f
  by_contra hf
  have hi := (hτ.option_iff_transcendental f).2 hf
  have h0 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hi (by rw [MvPolynomial.aeval_map_algebraMap, hz, map_zero])
  exact hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int
    (by rw [h0, map_zero]))

theorem dimBound {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) : V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

theorem regAt_4 {k : Type} [Field k] [NumberField k] {V : Variety k} {q s : ℕ}
    (𝒜 : V.Atlas q s) {x : V.X} {i : Fin (q + 1)} (hx : x ∈ (𝒜.U i).1) (j : Fin s) :
    RegAt x (𝒜.t i j) :=
  (𝒜.coordinates i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hx

theorem factorialDivisibility_4 (m : ℕ) : ∀ k : ℕ, m.factorial ^ k ∣ (k * m).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (Nat.mul_dvd_mul_right (factorialDivisibility_4 m k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem logDivisibility {S M : ℕ} (h : S * 2 ^ S ≤ M) :
    ((logInProof 1 S : ℕ+) : ℕ) ∣ ((factorial M : ℕ+) : ℕ) := by
  rw [logInProof, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
  exact (factorialDivisibility_4 _ S).trans (Nat.factorial_dvd_factorial h)

theorem boundBound (hL : NumberFieldPlaceCondition) {F : Type} [Field F] [NumberField F] (w : Place F)
    {N N' : ℕ+} (h : (N : ℕ) ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨c, hc⟩ := h
  have hc₀ : 0 < c := Nat.pos_of_ne_zero fun h₀ => N'.ne_zero (by rw [hc, h₀, mul_zero])
  have hN : N' = N * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w N ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem addLePow_57 {y : ℕ} (hy : 2 ≤ y) : y + 2 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; omega

theorem dimLePow_4 (g : ℕ) :
    g + 1 + dimInProof (g + 1) 5 + 1 ≤ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5) := by
  have hc : dimInProof (g + 1) 5 = 10 ^ 15 * (g + 2) ^ 5 := by simp only [dimInProof]; ring
  have h₁ : (g + 2) ^ 5 ≤ 32 * (g + 1) ^ 5 :=
    calc (g + 2) ^ 5 ≤ (2 * (g + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (g + 1) ^ 5 := by ring
  have h₂ : g + 1 ≤ (g + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  set y := 10 ^ 16 * (g + 1) ^ 5 with hy
  have h₃ : g + 1 + dimInProof (g + 1) 5 + 1 ≤ 4 * y := by
    rw [hc, hy]; nlinarith
  have h₄ : 2 ≤ y := by
    rw [hy]; nlinarith
  have h₅ : 4 * y < 2 ^ (y + 2) :=
    calc 4 * y < 4 * 2 ^ y := by have := Nat.lt_two_pow_self (n := y); omega
      _ = 2 ^ (y + 2) := by rw [pow_add]; norm_num [mul_comm]
  exact h₃.trans (h₅.le.trans (Nat.pow_le_pow_right (by norm_num) (addLePow_57 h₄)))

theorem sizeBound_16 (g : ℕ) :
    size (g + 1 + dimInProof (g + 1) 5) * 2 ^ size (g + 1 + dimInProof (g + 1) 5) ≤ fiveExponentials g := by
  set m := g + 1 + dimInProof (g + 1) 5
  have hm := dimLePow_4 g
  have h₁ : size m * 2 ^ size m ≤ 2 ^ (2 * size m) := by
    rw [two_mul, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := size m)).le
  have h₂ : 2 * size m ≤ 2 ^ 2 ^ (m + 1) := by
    have h := Nat.one_le_two_pow (n := m)
    calc 2 * size m = 2 ^ (2 ^ m + 1) := by rw [size, pow_succ']
      _ ≤ 2 ^ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_succ]; omega)
  have h₃ : size m * 2 ^ size m ≤ 2 ^ 2 ^ 2 ^ (m + 1) :=
    h₁.trans (Nat.pow_le_pow_right (by norm_num) h₂)
  refine h₃.trans ?_
  change _ ≤ 2 ^ 2 ^ 2 ^ 2 ^ 2 ^ (10 ^ 16 * (g + 1) ^ 5)
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num)
    (Nat.pow_le_pow_right (by norm_num) hm))

end TowerConditionArithmeticCondition

open TowerConditionArithmeticCondition in
theorem hsizeIndependent : TowerConditionArithmeticCondition := by
  intro hL hD hP hA hB g k _ _ V q s 𝒜 hsize F _ _ _ P hPU
  obtain ⟨z, hzPImpl, hzAImpl, hloc, hValuationIdentity⟩ := hP k V F P
  obtain ⟨hτ, aevalEqPolynomial, hderImpl⟩ := hD k V 𝒜.τ 𝒜.independent
  have hreg : ∀ i j, 𝒜.t i j ∈ z.A := fun i j => (hzAImpl _).2 (regAt_4 𝒜 (hPU i) j)
  let 𝒢 : Germ F :=
    { K := V.K
      s := V.dim
      T := 𝒜.τ
      basis := isTranscendenceBasisInProof_2 𝒜.independent hτ
      D := fun i => aevalEqPolynomial i
      dual := fun i j => by
        rw [hderImpl]
        rcases eq_or_ne i j with rfl | h
        · simp
        · simp [h, h.symm]
      z := z
      isLocal := hloc
      mvPolynomialEqEval := hValuationIdentity
      mem := fun i => hreg 0 (𝒜.base i) }
  have hdim : V.dim ≤ s := dimBound 𝒜
  have hqs : q + s ≤ g := hsize.1
  have hS := sizeBound_16 g
  have heightLeFinrank : size (g + 1 + dimInProof (g + 1) 5) ≤ fiveExponentials g :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans hS
  by_cases hR : 𝒢.IntermediateFieldValMaskMaskData (g + 1) 2 (g + 1) 1
  · right
    intro w i hbest j
    have hAevalIdentity_14 : ∀ i j, 𝒢.CoeffEvalCondition 2 (g + 1) (𝒜.t i j) := fun i j => by
      obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hsize.2 i j
      have hg : g ≤ size (g + 1) := (Nat.le_succ g).trans (sizeBound_3 _)
      exact ⟨hreg i j, H, hH,
        ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hz⟩
    obtain ⟨i₀, hi₀⟩ := hB F 𝒢 (g + 1) (g + 1) (q + 1) s 𝒜.t hR (by omega)
      (fun i j => ⟨𝒜.ne_zero i j, hAevalIdentity_14 i j⟩) (hA k V q s 𝒜 aevalEqPolynomial hderImpl).1 w
    have hB₁ : 1 ≤ w.bound (logInProof 1 (size (g + 1 + dimInProof (g + 1) 5))) := ((hL F).2.1 w _ 1).1
    refine (hbest.2 i₀ (hPU i₀) _ hB₁ (fun j => ?_) j).trans
      (boundBound hL w (logDivisibility hS))
    rw [← hzPImpl]
    exact hi₀ j
  · left
    have hex : ∃ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 ∧
        WittVectorMethod.NumberFieldSide.MatrixDerivationCondition 2 (size (g + 1 + dimInProof (g + 1) 1)) H ∧
          MvPolynomial.aeval (z.val ∘ 𝒜.τ) H = 0 := by
      by_contra hNeInProof
      push Not at hNeInProof
      exact hR ⟨show V.dim ≤ g + 1 by omega, le_rfl, le_rfl, fun H h₀ hs => hNeInProof H h₀ hs⟩
    obtain ⟨H, h₀, ⟨hd, hc⟩, hz⟩ := hex
    have hle : size (g + 1 + dimInProof (g + 1) 1) ≤ fiveExponentials g :=
      (sizeBound_2 (by
        have : dimInProof (g + 1) 1 ≤ dimInProof (g + 1) 5 := by
          unfold dimInProof; exact Nat.pow_le_pow_right (by omega) (by norm_num)
        omega)).trans heightLeFinrank
    refine exceptionalInProof hle ⟨H, h₀, ⟨hd, hc⟩, ?_⟩
    rw [← hzPImpl]
    exact hz

end Arithmetic.V.SharpForm
