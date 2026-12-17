import P.TranscendenceValuations.ResidueMaps.TransitionMap

set_option autoImplicit false
namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory
open UniformBounds ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {O : ValuationSubring K} {δ : Derivation k K K}
theorem isHomogeneousEqEval (mvPolynomialIff : ∀ a ∈ O, δ a ∈ O) {η Y : K} (e : η ∈ O) (y : Y ∈ O) (n : η ≠ 0) : η ^ 2 * δ (Y / η) ∈ O := by
  have : η ^ 2 * δ (Y / η) = η * δ Y - Y * δ η := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ sub_mem (mul_mem e (mvPolynomialIff _ y)) (mul_mem y (mvPolynomialIff _ e))
variable (O δ) in
def submoduleInProof_23 (r t : K) : Prop := t ≠ 0 ∧ r * δ t / t ∈ O
theorem submoduleInProof_23.mul {r a b : K} (p : submoduleInProof_23 O δ r a) (q : submoduleInProof_23 O δ r b) : submoduleInProof_23 O δ r (a * b) := ⟨mul_ne_zero p.1 q.1, by
  have : r * δ (a * b) / (a * b) = r * δ a / a + r * δ b / b := by
    have := p.1
    have := q.1
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  exact this ▸ add_mem p.2 q.2⟩
theorem submoduleInProof_23.fderivIdentity {r a : K} (p : submoduleInProof_23 O δ r a) : submoduleInProof_23 O δ r a⁻¹ := ⟨inv_ne_zero p.1, by
  have : r * δ a⁻¹ / a⁻¹ = -(r * δ a / a) := by
    have := p.1
    rw [Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ neg_mem p.2⟩
theorem submoduleInProof_23.pow {r a : K} (p : submoduleInProof_23 O δ r a) (n : ℕ) : submoduleInProof_23 O δ r (a ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp [O.zero_mem]⟩
  | succ n ih => exact pow_succ a n ▸ ih.mul p
theorem logLeNatAbs (mvPolynomialIff : ∀ a ∈ O, δ a ∈ O) {η ρ S : K} (e : η ∈ O) (r : ρ ∈ O) (s : S ∈ O) (e0 : η ≠ 0) (tendstoGtAtTop : ρ ≠ 0) (p c m : ℕ) :
    η ^ 2 * (ρ / (η ^ p * (η ^ c * ρ ^ m)⁻¹)) * δ (S * (η ^ p * (η ^ c * ρ ^ m)⁻¹)) ∈ O := by
  have a : submoduleInProof_23 O δ (η * ρ) η := ⟨e0, by
    rw [mul_assoc, mul_div_cancel_left₀ _ e0]
    exact mul_mem r (mvPolynomialIff _ e)⟩
  have b : submoduleInProof_23 O δ (η * ρ) ρ := ⟨tendstoGtAtTop, by
    rw [mul_right_comm, mul_div_cancel_right₀ _ tendstoGtAtTop]
    exact mul_mem e (mvPolynomialIff _ r)⟩
  obtain ⟨t0, t⟩ := (a.pow p).mul ((a.pow c).mul (b.pow m)).fderivIdentity
  generalize η ^ p * (η ^ c * ρ ^ m)⁻¹ = T at t0 t ⊢
  have : η ^ 2 * (ρ / T) * δ (S * T) = η * (S * (η * ρ * δ T / T) + η * ρ * δ S) := by
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  exact this ▸ mul_mem e (add_mem (mul_mem s t) (mul_mem (mul_mem e r) (mvPolynomialIff _ s)))
theorem valuationEqPow_2 {π : K} (u : IooCarrierCondition O π) (N : ℕ) : ∀ f : K, O.valuation π ^ N ≤ O.valuation f → O.valuation f ≤ 1 → ∃ (a : ℕ) (ε : K), O.valuation ε = 1 ∧ f = π ^ a * ε := by
  induction N with
  | zero => exact fun f p q => ⟨0, f, q.antisymm (by simpa using p), by simp⟩
  | succ N ih =>
    intro f p q
    rcases q.eq_or_lt with q | q
    · exact ⟨0, f, q, by simp⟩
    have v : 0 < O.valuation π := (Valuation.pos_iff _).2 u.1
    obtain ⟨a, ε, e, h⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ v, ← pow_succ]; exact p) (by rw [map_div₀, div_le_one₀ v]; exact u.2.2 f q)
    exact ⟨a + 1, ε, e, by rw [pow_succ, mul_right_comm, ← h, div_mul_cancel₀ _ u.1]⟩
theorem drop [CharZero k] (o : Over k O) (mvPolynomialIff : ∀ a ∈ O, δ a ∈ O) {π f : K} (u : IooCarrierCondition O π) (d : δ π = 1) {N : ℕ} (p : O.valuation π ^ (N + 1) ≤ O.valuation f) (q : O.valuation f < 1) :
    O.valuation π ^ N ≤ O.valuation (δ f) := by
  obtain ⟨a, ε, e, rfl⟩ := valuationEqPow_2 u _ f p q.le
  rcases a with _ | a
  · simp [e] at q
  have n : O.valuation ((a + 1 : ℕ) : K) = 1 := by
    have z : ((a + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 a.succ_ne_zero
    have h1 := (O.valuation_le_one_iff _).2 (o ((a + 1 : ℕ) : k))
    have h2 := (O.valuation_le_one_iff _).2 (o ((a + 1 : ℕ) : k)⁻¹)
    rw [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 ((_root_.map_ne_zero _).2 z))] at h2
    rw [← map_natCast (algebraMap k K)]
    exact h1.antisymm h2
  have c : δ (π ^ (a + 1) * ε) = π ^ a * ((a + 1 : ℕ) * ε + π * δ ε) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, d]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    ring
  have w : O.valuation (((a + 1 : ℕ) : K) * ε) = 1 := by rw [map_mul, n, e, one_mul]
  rw [c, map_mul, Valuation.map_add_eq_of_lt_left _ (by
    rw [w, map_mul]
    exact mul_lt_one_of_lt_of_le u.2.1 ((O.valuation_le_one_iff _).2 (mvPolynomialIff _ ((O.valuation_le_one_iff _).1 e.le)))), w, mul_one, map_pow]
  rw [map_mul, e, mul_one, map_pow, pow_succ, pow_succ] at p
  exact le_of_mul_le_mul_right p ((Valuation.pos_iff _).2 u.1)
variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem scalarColumnImage (h c : σ → K) (m : ∀ a b, c b * D a (h b) ∈ O) : (∏ b, c b) * evalInProof D h ∈ O := by
  rw [evalInProof, ← Matrix.det_mul_row, Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => m _ _)
theorem valuationEqOne_6 {u : σ → K} (du : ∀ a b, D a (u b) = if a = b then 1 else 0) (i : σ) (f : K) : evalInProof D (Function.update u i f) = D i f := by
  have : (Matrix.of fun a b => D a (Function.update u i f b)) = (1 : Matrix σ σ K).updateCol i fun a => D a f := by
    ext a b
    by_cases h : b = i
    · subst h
      simp
    · simp [h, du, Matrix.one_apply]
  rw [evalInProof, this, ← Matrix.cramer_apply, Matrix.cramer_one]
  rfl
theorem evalEqPow [CharZero k] (vEqZero : MatrixIsHomogeneousCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) {z u : σ → K} {i : σ} (f : subringInProof_4 z D) (d : IsTranscendenceBasisValuation k O u i) (p : IooCarrierCondition O (u i)) :
    evalInProof D u ≠ 0 ∧ ∃ D', subringInProof_4 (k := k) u D' ∧ (∀ h, evalInProof D h = evalInProof D u * evalInProof D' h) ∧ ∀ a, ∀ y ∈ O, D' a y ∈ O := by
  obtain ⟨⟨D', f', -⟩, h⟩ := vEqZero k K f.fg σ u d.1
  refine ⟨(h z D f).1, D', f', (h z D f).2 D' f', fun a y m => aevalEqPolynomial k K f.fg σ O u i ((D' a).restrictScalars ℤ) d p ?_ y trivial m⟩
  rintro _ (⟨c, rfl⟩ | ⟨b, rfl⟩) -
  · exact (show D' a (algebraMap k K c) = 0 from (D' a).map_algebraMap c).symm ▸ O.zero_mem
  · refine (show D' a (u b) = _ from f'.dual a b).symm ▸ ?_
    split_ifs
    exacts [O.one_mem, O.zero_mem]
theorem addGtCard [CharZero k] (vEqZero : MatrixIsHomogeneousCondition) (valuationIff : RelativeInequalityAtValuation) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (uniformBounds_2 : RelativeInequalityAtCardCondition) {ι : Type} [Fintype ι] {z y u : σ → K} (f : subringInProof_4 z D) {x : ι → K} {b : ι} (b0Impl : x b ≠ 0) {i : σ}
    (hy : ∀ j, y j ∈ range fun l => x l / x b) (hu : ∀ j ≠ i, u j ∈ range fun l => x l / x b) (finsuppStrictBound : evalInProof D y ≠ 0) {m c : ℕ} {g : K} (valuationLtOne : TwoFamGenSymData D m (fun O => ht x O ^ c) g) :
    TwoFamGenSymData D (m + 2) (fun O => ht x O ^ (c + 4 * Fintype.card σ)) (g * (x b ^ (2 * Fintype.card σ) * evalInProof D y) ^ 2) ∧ TwoFamGenSymData D (m + 2) (fun O => ht x O ^ (c + 4 * Fintype.card σ))
      (x b ^ (c + 4 * Fintype.card σ) * evalInProof D y ^ (m + 1) * evalInProof D (Function.update u i (g / (x b ^ c * evalInProof D y ^ m)))) := by
  refine forall_and.1 fun O => imp_and.1 fun o => ?_
  rcases valuationIff k K f.fg σ z D f O o with t | ⟨v, j, d, p⟩
  · have : ∀ a, BoundedByJacobianPower D O (m + 2) a (ht x O ^ (c + 4 * Fintype.card σ)) := fun a => by
      have := ((t 1).pow (m + 1)).mul (t a)
      simp only [one_pow, one_mul, mul_one] at this
      exact this.mono (one_le_pow_of_one_le' (oneBound_2 _ _) _)
    exact ⟨this _, this _⟩
  obtain ⟨submoduleInProof_24, D', -, ch, mvPolynomialIff⟩ := evalEqPow vEqZero aevalEqPolynomial f d p
  have polynomialInProof := fun m g γ => (uniformBounds_2 k K f.fg σ z D f O o).2.1 v j m g γ d p
  obtain ⟨X, -, xNeZeroIsHomogeneousXNotMem, hX⟩ := valuationDistinct x O
  have elimInr_10 : 0 < O.valuation X := (Valuation.pos_iff _).2 xNeZeroIsHomogeneousXNotMem
  have gMemIdeal : ∀ l, x l / X ∈ O := fun l => (O.valuation_le_one_iff _).1 (by rw [map_div₀, div_le_one₀ elimInr_10, hX]; exact heightBound _ _ l)
  have key : ∀ m c g, BoundedByJacobianPower D O m g (ht x O ^ c) ↔ g / (X ^ c * evalInProof D v ^ m) ∈ O := fun m c g => by
    rw [polynomialInProof, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (mul_ne_zero (pow_ne_zero _ xNeZeroIsHomogeneousXNotMem) (pow_ne_zero _ submoduleInProof_24))), map_mul, map_pow, map_pow, hX]
  obtain ⟨η, hη⟩ : ∃ η, η = x b / X := ⟨_, rfl⟩
  have hValuePos_3 : η ≠ 0 := hη ▸ div_ne_zero b0Impl xNeZeroIsHomogeneousXNotMem
  have hHMembership : η ∈ O := hη ▸ gMemIdeal b
  have q : ∀ a, ∀ s ∈ range fun l => x l / x b, η ^ 2 * D' a s ∈ O := by
    rintro a _ ⟨l, rfl⟩
    have := isHomogeneousEqEval (mvPolynomialIff a) hHMembership (gMemIdeal l) hValuePos_3
    rwa [show x l / X / η = x l / x b by rw [hη, div_div_div_cancel_right₀ xNeZeroIsHomogeneousXNotMem]] at this
  have hMulEqOneLeMulOfOneLeOfOneLe_3 := scalarColumnImage y (fun _ => η ^ 2) fun a j => q a _ (hy j)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul] at hMulEqOneLeMulOfOneLeOfOneLe_3
  have idealMvPowerSeries_4 := (key _ _ _).1 (valuationLtOne O o)
  have submoduleInProof_41 : x b = η * X := by rw [hη, div_mul_cancel₀ _ xNeZeroIsHomogeneousXNotMem]
  have j0Impl : evalInProof D' y ≠ 0 := right_ne_zero_of_mul (ch y ▸ finsuppStrictBound)
  have e : g / (x b ^ c * evalInProof D y ^ m) = g / (X ^ c * evalInProof D v ^ m) * (η ^ (2 * Fintype.card σ * m) * (η ^ c * (η ^ (2 * Fintype.card σ) * evalInProof D' y) ^ m)⁻¹) := by
    rw [submoduleInProof_41, ch y, pow_mul η _ m]
    simp only [mul_pow]
    field_simp
  have prodApply := scalarColumnImage (D := D') (O := O) (Function.update u i (g / (x b ^ c * evalInProof D y ^ m))) (fun j => η ^ 2 * if j = i then η ^ (2 * Fintype.card σ) * evalInProof D' y /
      (η ^ (2 * Fintype.card σ * m) * (η ^ c * (η ^ (2 * Fintype.card σ) * evalInProof D' y) ^ m)⁻¹) else 1) fun a j => by
    by_cases h : j = i
    · rw [h, if_pos rfl, Function.update_self, e]
      exact logLeNatAbs (mvPolynomialIff a) hHMembership hMulEqOneLeMulOfOneLeOfOneLe_3 idealMvPowerSeries_4 hValuePos_3 (mul_ne_zero (pow_ne_zero _ hValuePos_3) j0Impl) _ _ _
    · rw [if_neg h, mul_one, Function.update_of_ne h]
      exact q a _ (hu j h)
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _), Finset.prod_const, Finset.card_univ, ← pow_mul] at prodApply
  rw [key, key, ch (Function.update _ _ _)]
  generalize evalInProof D' (Function.update u i (g / (x b ^ c * evalInProof D y ^ m))) = Z at prodApply ⊢
  rw [submoduleInProof_41, ch y, show 4 * Fintype.card σ = 2 * Fintype.card σ * 2 by ring]
  rw [pow_mul η _ m] at prodApply
  generalize 2 * Fintype.card σ = n at *
  constructor
  · convert mul_mem idealMvPowerSeries_4 (pow_mem hMulEqOneLeMulOfOneLeOfOneLe_3 2) using 1
    simp only [mul_pow, pow_add, pow_mul]
    field_simp
  · convert prodApply using 1
    simp only [mul_pow, pow_add, pow_mul]
    field_simp
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory
