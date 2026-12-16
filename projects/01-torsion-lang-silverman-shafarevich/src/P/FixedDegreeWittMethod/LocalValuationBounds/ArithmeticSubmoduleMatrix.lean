module
public import P.FixedDegreeWittMethod.LocalValuationBounds.BoundedDegree
public import P.EffectiveVojtaInequality.WittTaylorExpansion.NatDegreeMvPolynomial
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticCondition263Proj
public import P.FixedDegreeWittMethod.LocalValuationBounds.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.Loc.SizedImpl
open Polynomial ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V.UniformlyEncardCondition

def PrimeCharPCondition_157 (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, OfEquivEquivCondition p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    OfEquivEquivCondition p K n x c (WittVector.teichmuller p (θ.coeff 0)) → OfEquivEquivCondition p K n x c (WittVector.teichmuller p u) →
    OfEquivEquivCondition p K n x c' θ

def PrimeCharPCondition_214 (δ n isAdicCompleteIdeal_2 : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinitePlaceInProof k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : MatrixInProof (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : idealMvPowerSeries K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.SubringLamCondition (isAdicCompleteIdeal_2 * infinitePlaceInProof) (k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k) → T.vp.coeff 0 ≠ 0 →
    T.formsImpl ⊆ Set.range r → R ∈ submoduleDep p _ K 1 k → R ∈ submoduleDep p _ K (Sum.elim 0 1) infinitePlaceInProof →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ Arithmetic.V.UniformlyEncardCondition.submoduleInProof_17 p K n r (2 * k2Impl isAdicCompleteIdeal_2 infinitePlaceInProof k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem huSubsingletonOrNontrivial (hs : PrimeCharPCondition_2) (G c n : ℕ) : PrimeCharPCondition_157 G c n (natDegreeMvPolynomial G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg oneLeExpExp hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMulEqSubmatrix, -, int, hMonoInt, mulI, -⟩ := hs p K n η S x
  have hByIdentity_45 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → OfEquivEquivCondition p K n x a z → OfEquivEquivCondition p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have hWittVectorIdentity_9 : ∀ a : ℕ, OfEquivEquivCondition p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hWittVector_4 : ∀ {a : ℕ} {z : WittVector p S}, OfEquivEquivCondition p K n x a z → ∀ m : ℕ,
      OfEquivEquivCondition p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have classDefReducibilityInProof : ∀ {a : ℝ} {y : S}, y ∈ submoduleInProof_17 p K n x a → ∀ m : ℕ, y ^ m ∈ submoduleInProof_17 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMulEqSubmatrix _ _ _ _ ih hy
  have hWittVectorMembership : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, OfEquivEquivCondition p K n x C (f k)) →
      OfEquivEquivCondition p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (OfEquivEquivCondition p K n x C) (fun a b ha hb => (hMonoInt C a b ha hb).1) (hWittVectorIdentity_9 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ submoduleInProof_17 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := classDefReducibilityInProof h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleInProof_17 p K n x (natDegreeMvPolynomial G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show natDegreeMvPolynomial G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hIcoMembership : OfEquivEquivCondition p K n x (natDegreeMvPolynomial G c i) (mvPowerSeries_5 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast monotoneInProof_14 G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [mvPowerSeries_5, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have logHeightLeFinrank : OfEquivEquivCondition p K n x (c + G * natDegreeMvPolynomial G c i : ℕ) (g.eval (mvPowerSeries_5 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hWittVectorMembership _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hByIdentity_45 (by gcongr) (mulI _ _ _ _ (hg k) (hWittVector_4 hIcoMembership k))
      have hidImpl := evalIdentity_46 (j := i + 1) g θ (by omega)
      rw [oneLeExpExp] at hidImpl
      simp only [WittVector.zero_coeff] at hidImpl
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have naturalInProof_59 : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (mvPowerSeries_5 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hidImpl.symm - θ.coeff (i + 1) * hD
      rw [naturalInProof_59]
      refine Submodule.neg_mem _ ?_
      have hm := hMulEqSubmatrix _ _ _ _ (hu0 (i + 1) hj) (logHeightLeFinrank (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * natDegreeMvPolynomial G c i) ≤ natDegreeMvPolynomial G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * natDegreeMvPolynomial G c i
        nlinarith [Nat.zero_le (natDegreeMvPolynomial G c i)]
      calc _ = ((c + (c + G * natDegreeMvPolynomial G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast monotoneInProof_14 G c hj.le) (main j hj)

open Arithmetic.WittVectorMethod.Loc.ArithmeticCondition_263 in
theorem infinitePlaceCharP (hSLImpl : PrimeCharPCondition_2) (hCIImpl : PrimeCharPCondition_41) (epInProof_4 : UnivEraseCondition) (hTB : SubmoduleMonotoneCondition) {δ n c₁ c₂ : ℕ}
    (hc₁ : PrimeCharPCondition_157 δ 2 n c₁) (hc₂ : PrimeCharPCondition_157 1 (3 + δ * c₁) n c₂) : PrimeCharPCondition_214 δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ infinitePlaceInProof k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE epInProof_3 hvp idealSpan_48 aevalCoeff_5 hTrdegEqBy_2 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set coeffInProof_68 := T.vp.coeff 0 with hCoeffDistinct_4
  set k₂ := k2Impl (c₂ + 1) infinitePlaceInProof k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.aLePow a] (Sum.elim (T.y · a) fun v => ![T.polynomialMvPolynomial v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := finsuppMembership r t
  let u : A → Ω := fun _ => coeffInProof_68⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, OfEquivEquivCondition p K n x 1 (x l) := (hSLImpl p K n _ _ x).2.2.2.1
  have hx' : ∀ o, OfEquivEquivCondition p K n x' 1 (x' o) := (hSLImpl p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, OfEquivEquivCondition p K n x' c a → OfEquivEquivCondition p K n x' c' b →
      OfEquivEquivCondition p K n x' (c + c' : ℕ) (a * b) := (hSLImpl p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have hWittVectorIdentity_3 : ∀ j, OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : OfEquivEquivCondition p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, OfEquivEquivCondition p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * coeffInProof_68⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (hWittVectorIdentity_3 j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.polynomialMvPolynomial i (T.s i a)
  have hProjEqProjIdentity : ∀ i a, proj a (Θ i) = T.polynomialMvPolynomial i (T.s i a) := fun i a => projIdentity_12 _ a
  have hderImpl : ∀ i τ, (derivative (∏ σ, (X - C (T.polynomialMvPolynomial i σ)))).eval (T.polynomialMvPolynomial i τ) = T.g' i τ := fun i τ => by
    have := epInProof_4 _ _ (T.polynomialMvPolynomial i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, MatrixInProof.g', ← this]
    simp
  have hΘ : ∀ i, OfEquivEquivCondition p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.polynomialMvPolynomial i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * coeffInProof_68⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((natDegreeLeCard_2 _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact gcongrInProof hSLImpl (hconst l) (by norm_num)
    · refine wIdentity_3 fun a => ?_
      rw [projEqEval, map_zero, hProjEqProjIdentity, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (epInProof_3.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, derivative_map, projEqEval, hProjEqProjIdentity, hderImpl]
      show (T.ia i a).coeff 0 * coeffInProof_68⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact gcongrInProof hSLImpl (hWittVectorIdentity_3 (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let wittVector_123 : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.zeroLocusNeEval i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (wittVector_123 i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => wittVector_11 fun a => T.z i (T.s i a)
  have realInProof_45 : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => projIdentity_12 _ a
  have hProjEqEp : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjIdentity]; exact epInProof_4 _ _ (T.polynomialMvPolynomial i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [projEqEval, hProjEqProjIdentity]; exact epInProof_4 _ _ (T.polynomialMvPolynomial i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, OfEquivEquivCondition p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    evalInProof_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard_4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, OfEquivEquivCondition p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    evalInProof_3 hSLImpl x' _ (natDegree_map_le.trans ((univLeCard_4 _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hZImpl : ∀ i, OfEquivEquivCondition p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = coeffInProof_68 := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (epInProof_3.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * coeffInProof_68⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact gcongrInProof hSLImpl (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact gcongrInProof hSLImpl (((hSLImpl p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact gcongrInProof hSLImpl (wittVector_12 hSLImpl x' 0) (by push_cast; positivity)
    · refine wIdentity_3 fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, hProjEqEp, hpL, realInProof_45]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeffEqProj, hProjEqEp, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * coeffInProof_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * coeffInProof_68⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeffEqProj (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * coeffInProof_68⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * coeffInProof_68⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * coeffInProof_68⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact gcongrInProof hSLImpl (hmul' _ _ _ _ (hinv _) (wittVectorTeichmuller_8 (hL i))) (by push_cast; linarith)
    · exact gcongrInProof hSLImpl (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have hvImpl : OfEquivEquivCondition p K n x 1 (WittVector.teichmuller p fun _ : A => coeffInProof_68) := hx (.inr (.inl 1))
  have hclear := elimMemAdd hSLImpl hCIImpl hn x (fun _ => coeffInProof_68) u (funext fun _ => mul_inv_cancel₀ hvp) hvImpl Y (fun j => hx _)
    Z c₂ hZImpl R k infinitePlaceInProof aevalCoeff_5 hTrdegEqBy_2
  have hLogBound_46 := comapLinearMap hSLImpl (coeffMemPow_2 hn (hx (.inr (.inl 2)))) q
  have hvv := comapLinearMap hSLImpl (coeffMemPow_2 hn hvImpl) (infinitePlaceInProof * q)
  rw [powEqOne_16] at hLogBound_46
  rw [Nat.cast_mul, mul_assoc, powEqOne_16, mul_one] at hvv
  have hW := (hSLImpl p K n _ _ x).2.2.1 _ _ _ _ ((hSLImpl p K n _ _ x).2.2.1 _ _ _ _ hLogBound_46 hvv) hclear
  obtain ⟨RingExpCharExpCharTheory, hQW, hWeq⟩ := Submodule.mem_map.1 (sMemSubmodule hSLImpl hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, k2Impl]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinitePlaceInProof,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinitePlaceInProof)]))
  have hWa : ∀ a, ev K _ x RingExpCharExpCharTheory a = (T.aLePow a).coeff 0 ^ q * coeffInProof_68 ^ (infinitePlaceInProof * q) * (coeffInProof_68 ^ (c₂ * infinitePlaceInProof * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun hWeq a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, depIdentity_2]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, finsuppMembership, projEqWittVector, t, st]
    · exact realInProof_45 i a
  have htrace := traceMembership hSLImpl hTB hn r t (fun a => (T.epImpl a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have hmapImpl : (∏ a, (X - C (T.matrixInProof_43 j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.epImpl a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← hmapImpl, coeff_map, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := idealSpan_48 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.epImpl a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.matrixInProof_43 j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l)) RingExpCharExpCharTheory k₂ hQW
  obtain ⟨l₀, hl₀⟩ := idealSpan_48 (Or.inl rfl)
  have hValuationLeOne := comapLinearMap hSLImpl (coeffMemPow_2 hn ((hSLImpl p K n _ _ r).2.2.2.1 l₀)) q
  rw [powEqOne_16, hl₀] at hValuationLeOne
  refine ⟨T.normedFieldEqNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) * ev K _ x RingExpCharExpCharTheory a,
    sMemSubmodule hSLImpl ((hSLImpl p K n _ _ r).2.2.1 _ _ _ _ hValuationLeOne htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.aLePow a).coeff 0 * T.β.coeff 0 * coeffInProof_68 ^ ((c₂ + 1) * infinitePlaceInProof + 1) := fun a => by
    rw [← (epInProof_3.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, coeffIdentity_4]
  have hCoeffIdentity_32 : coeffInProof_68 = T.normedFieldEqNorm.coeff 0 * ∑ a, (T.epImpl a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff epInProof_3.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * coeffInProof_68 ^ q * ev K _ x RingExpCharExpCharTheory a := fun a => by
    rw [hWa a, hc₀ a, hbe a]
    ring
  have isIntegralInProof_184 : (∑ a, (T.epImpl a).coeff 0 ^ k₂) ^ q = ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * coeffInProof_68 ^ q = c₀ * (T.normedFieldEqNorm.coeff 0 ^ q * ∑ a, (T.epImpl a).coeff 0 ^ (q * k₂)) by
    rw [hCoeffIdentity_32, mul_pow, isIntegralInProof_184]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open Arithmetic.WittVectorMethod.Core in
theorem infinitePlaceHcert (epInProof_5 : PrimeCharPCondition_36) {δ n isAdicCompleteIdeal_2 : ℕ} (hCNotMemAdjoin : PrimeCharPCondition_214 δ n isAdicCompleteIdeal_2) : AlgInfinitePlaceCondition_2 δ n isAdicCompleteIdeal_2 := by
  intro γ σ ν η ζ φ _ _ 𝒜 infinitePlaceInProof k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW mulRightInProof hcert infinitePlaceHcert_2 hR1 hR2Impl hform hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ResidueGeometry.PrimeFieldClosure p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (toLexIdentity (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ toLexIdentity
  have hcomp : (polynomialAlgebraicNumbers c x).comp up = polynomialAlgebraicNumbers c x' := renameIdentity_13 c x toLexIdentity
  have aevalEqEvalEval : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (polynomialAlgebraicNumbers c x) t = subInProof_4 c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have smoothCurve_4 : (mvPolynomialInProof_151 𝒜 δ f).W = 𝒜.W.map up := rfl
  have hGetDIdentity : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hSubmoduleFrameIdentity : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i = (𝒜.polynomialMvPolynomial (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hGetDIdentity_2 : ∀ i, (mvPolynomialInProof_151 𝒜 δ f).zzImpl i = (𝒜.zzImpl (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have hboundInProof : ∀ j, (mvPolynomialInProof_151 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have nthInProof : (mvPolynomialInProof_151 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hDx : polynomialAlgebraicNumbers c x (mvPolynomialInProof_151 𝒜 δ f).D = polynomialAlgebraicNumbers c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have hInrIdentity_9 : polynomialAlgebraicNumbers c x (mvPolynomialInProof_151 𝒜 δ f).β = x (evalEqUniv f (.inr (.inr 1))) := mvPolynomialIdentity_303 c x _
  have hunit : IsUnit (polynomialAlgebraicNumbers c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨hValuationEqOne, hHcertWittVector_2, hHcertWittVector_3, hHcertWittVector⟩ := (hcert (WittVector p Ω) (polynomialAlgebraicNumbers c x)).1 hunit
  have hIsUnitIdentity : IsUnit (polynomialAlgebraicNumbers c x' 𝒜.D) := hDx ▸ hValuationEqOne
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := epInProof_5 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have hMonicEqPolynomial_2 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).Monic := by
    rw [smoothCurve_4]
    exact (𝒜.monic.1.map up).map _
  have hMonicEqBy_2 : ∀ i, (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).Monic := by
    intro i
    rw [hGetDIdentity]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, hIsIntegralIdentity_15⟩ := roots _ hMonicEqPolynomial_2 hHcertWittVector_3
  choose ρ hρ integrableInProof_22 using fun i => roots _ (hMonicEqBy_2 i) (hHcertWittVector i)
  have hNatDegreeIdentity_12 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree = 𝒜.W.natDegree := by
    rw [smoothCurve_4, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have hNatDegreeEqGetD : ∀ i, (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree = (𝒜.idealMvPolynomial (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [hGetDIdentity, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree) := ⟨⟨0, by rw [hNatDegreeIdentity_12]; exact hW⟩⟩
  have hEp : ∀ a, subInProof_4 c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, smoothCurve_4, aevalEqEvalEval] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i).eval₂ (polynomialAlgebraicNumbers c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).eval (((mvPolynomialInProof_151 𝒜 δ f).polynomialMvPolynomial i).eval₂ (polynomialAlgebraicNumbers c x) (Θ a)) = 0 := by
      rw [eval_map, hGetDIdentity, hSubmoduleFrameIdentity, aevalEqEvalEval, aevalEqEvalEval]
      exact (infinitePlaceHcert_2 (WittVector p Ω) x' (Θ a) hIsUnitIdentity (hEp a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (mvPolynomialInProof_151 𝒜 δ f).InjInjectivePadicValNatData (polynomialAlgebraicNumbers c x) (Fin ((mvPolynomialInProof_151 𝒜 δ f).W.map (polynomialAlgebraicNumbers c x)).natDegree)
      (fun i => Fin (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨hIsIntegralIdentity_15, integrableInProof_22⟩, oneLtLog := ⟨hΘ, hρ⟩, polynomialMvPolynomial := hs }
  obtain ⟨T, r', hElimIdentity_2, hok, hr', hrange⟩ := ((hcert (WittVector p Ω) (polynomialAlgebraicNumbers c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, hEp_4, hPowBound_72, submoduleMatrix_216, hEqInProof_37⟩ := hElimIdentity_2
  have hrrImpl : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have idealSpan_48 : T.formsImpl ⊆ Set.range r := by
    rw [← hrrImpl, hrange]
  have hCoeffDistinct_4 : T.vp.coeff 0 ≠ 0 := by
    rw [hEp_4]
    exact coeffNeZero_2 hHcertWittVector_2
  have hcard : ∀ i, Fintype.card (Fin (((mvPolynomialInProof_151 𝒜 δ f).idealMvPolynomial i).map (polynomialAlgebraicNumbers c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, hNatDegreeEqGetD]
    exact mulRightInProof i
  have hmainImpl : ∀ a, ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (ResidueGeometry.PrimeFieldClosure p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine hform Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (isUnitCoeff_3 hIsUnitIdentity) (fun j _ => by rw [hEp a]) ?_ ?_ ?_
    · intro j
      have h := (hEqInProof_37 a).2.2 j
      rw [hDx, hboundInProof, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : polynomialAlgebraicNumbers c x' 𝒜.D * T.z i (T.s i a) =
          subInProof_4 c x' (subInProof_4 c x' (Θ a) (𝒜.polynomialMvPolynomial (f.getD 𝒜.inf) i)) (𝒜.zzImpl (f.getD 𝒜.inf) i) := by
        have h := (submoduleMatrix_216 i (T.s i a)).2.2
        rw [hDx] at h
        rw [h, hTs]
        show ((mvPolynomialInProof_151 𝒜 δ f).zzImpl i).eval₂ (polynomialAlgebraicNumbers c x) (ρ i (s i a)) = _
        rw [← hs i a, hGetDIdentity_2, hSubmoduleFrameIdentity, aevalEqEvalEval, aevalEqEvalEval]
      exact fun j _ => by rw [e]
    · have h := (hEqInProof_37 a).2.1
      rw [hDx, nthInProof, aevalEqEvalEval] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hCNotMemAdjoin p (ResidueGeometry.PrimeFieldClosure p) Ω infinitePlaceInProof k η ζ _ (Fin M) _ T r
    (ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀) R hn hcard hok hCoeffDistinct_4 idealSpan_48 hR1 hR2Impl hmainImpl
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, hPowBound_72, hInrIdentity_9]
  rfl

def arithmeticSubmoduleMatrix_30 (δ n : ℕ) : ℕ := natDegreeMvPolynomial 1 (3 + δ * natDegreeMvPolynomial δ 2 n) n + 1

theorem leTransMonotoneLe {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    natDegreeMvPolynomial G c n ≤ natDegreeMvPolynomial G' c' n' := by
  refine le_trans ?_ (monotoneInProof_14 G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem succLeSuccLeRflLe {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : arithmeticSubmoduleMatrix_30 δ n ≤ arithmeticSubmoduleMatrix_30 g g :=
  Nat.succ_le_succ (leTransMonotoneLe le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (leTransMonotoneLe hδ le_rfl hn)) 3) hn)

theorem arithmeticSubmoduleMatrix_66 (hSLImpl : PrimeCharPCondition_2) (hCIImpl : PrimeCharPCondition_41) (epInProof_4 : UnivEraseCondition) (hTB : SubmoduleMonotoneCondition) (hW : PrimeCharPCondition_36) (δ n : ℕ) :
    AlgInfinitePlaceCondition_2 δ n (arithmeticSubmoduleMatrix_30 δ n) :=
  infinitePlaceHcert hW (infinitePlaceCharP hSLImpl hCIImpl epInProof_4 hTB (huSubsingletonOrNontrivial hSLImpl _ _ _) (huSubsingletonOrNontrivial hSLImpl _ _ _))

end Arithmetic.WittVectorMethod.Loc.SizedImpl
