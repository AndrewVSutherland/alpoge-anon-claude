module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData

theorem logIdentity_23 (q : ℚ) : ht q = Real.log (max q.num.natAbs q.den : ℕ) := by
  unfold ht; rw [Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]

theorem maxEqExp_4 (q : ℚ) : ((max q.num.natAbs q.den : ℕ) : ℝ) = Real.exp (ht q) := by
  rw [logIdentity_23, Real.exp_log (Nat.cast_pos.2 (lt_of_lt_of_le q.pos (le_max_right _ _)))]

theorem denLeExp (q : ℚ) : (q.den : ℝ) ≤ Real.exp (ht q) := by
  rw [← maxEqExp_4]; exact_mod_cast le_max_right _ _

theorem numLeExp_2 (q : ℚ) : |(q.num : ℝ)| ≤ Real.exp (ht q) := by
  rw [← maxEqExp_4]
  have h : (q.num.natAbs : ℝ) ≤ ((max q.num.natAbs q.den : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

theorem logBound_220 {z : ℤ} {M : ℝ} (hM : 1 ≤ M) (hz : |(z : ℝ)| ≤ M) : ht (z : ℚ) ≤ Real.log M := by
  rw [logIdentity_23, Rat.num_intCast, Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  rw [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Nat.cast_one]
  exact max_le hz hM

def ArithmeticCondition_416 (q : ℚ) (R : ℝ) : Prop := ∃ z : ℤ, (z : ℚ) = q ∧ |(z : ℝ)| ≤ R

theorem ArithmeticCondition_416.mono {q : ℚ} {R R' : ℝ} (h : ArithmeticCondition_416 q R) (hR : R ≤ R') : ArithmeticCondition_416 q R' :=
  let ⟨z, hz, hb⟩ := h; ⟨z, hz, hb.trans hR⟩

theorem ArithmeticCondition_416.add {a b : ℚ} {R R' : ℝ} (ha : ArithmeticCondition_416 a R) (hb : ArithmeticCondition_416 b R') : ArithmeticCondition_416 (a + b) (R + R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  exact ⟨z + z', by push_cast; ring, by push_cast; exact (abs_add_le _ _).trans (add_le_add hz hz')⟩

theorem ArithmeticCondition_416.mul {a b : ℚ} {R R' : ℝ} (ha : ArithmeticCondition_416 a R) (hb : ArithmeticCondition_416 b R') : ArithmeticCondition_416 (a * b) (R * R') := by
  obtain ⟨z, rfl, hz⟩ := ha
  obtain ⟨z', rfl, hz'⟩ := hb
  refine ⟨z * z', by push_cast; ring, ?_⟩
  push_cast
  rw [abs_mul]
  exact mul_le_mul hz hz' (abs_nonneg _) ((abs_nonneg _).trans hz)

theorem ArithmeticCondition_416.natCast (n : ℕ) : ArithmeticCondition_416 n n := ⟨n, by push_cast; rfl, by simp⟩

theorem ArithmeticCondition_416.mprInProof {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, ArithmeticCondition_416 (f s) (R s)) :
    ArithmeticCondition_416 (∑ s ∈ S, f s) (∑ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a S)).add (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem ArithmeticCondition_416.inlMemInr {σ : Type} (S : Finset σ) (f : σ → ℚ) (R : σ → ℝ) (h : ∀ s ∈ S, ArithmeticCondition_416 (f s) (R s)) :
    ArithmeticCondition_416 (∏ s ∈ S, f s) (∏ s ∈ S, R s) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem ArithmeticCondition_416.pow {a : ℚ} {R : ℝ} (h : ArithmeticCondition_416 a R) (n : ℕ) : ArithmeticCondition_416 (a ^ n) (R ^ n) := by
  induction n with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem denExp (q : ℚ) : ArithmeticCondition_416 (q.den * q) (Real.exp (ht q)) :=
  ⟨q.num, by rw [mul_comm, Rat.mul_den_eq_num], numLeExp_2 q⟩

theorem aevalIdentity_49 {τ : Type} [Fintype τ] {N : ℕ} (S : τ → Finset (Fin N →₀ ℕ)) (γ : τ → (Fin N →₀ ℕ) → ℚ)
    (g : Fin N → ℚ) (d : ℕ) (B₁ B₂ : ℝ) (hd : ∀ s, ∀ α ∈ S s, ∀ n, α n ≤ d)
    (hγ : ∀ s, ∀ α ∈ S s, ht (γ s α) ≤ B₁) (hg : ∀ n, ht (g n) ≤ B₂) :
    ∃ Q : ℚ, Q ≠ 0 ∧ ∀ s, ArithmeticCondition_416 (Q * ∑ α ∈ S s, γ s α * ∏ n, g n ^ α n)
      ((S s).card * (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d))) := by
  classical
  set Γ : ℕ := ∏ s, ∏ α ∈ S s, (γ s α).den with hΓ
  set Δ : ℕ := ∏ n, (g n).den ^ d with hΔ
  have hProdPosIdentity : 0 < Γ := Finset.prod_pos fun s _ => Finset.prod_pos fun α _ => (γ s α).pos
  have hValuePos_39 : 0 < Δ := Finset.prod_pos fun n _ => pow_pos (g n).pos d
  have hPullEqSubmoduleSystem : (Γ : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := by
    rw [Real.exp_nat_mul, hΓ]
    push_cast
    calc ∏ s, ∏ α ∈ S s, ((γ s α).den : ℝ) ≤ ∏ s, ∏ α ∈ S s, Real.exp B₁ := by
          gcongr with s _ α hα
          exact (denLeExp _).trans (Real.exp_le_exp.2 (hγ s α hα))
      _ = Real.exp B₁ ^ (∑ s, (S s).card) := by
          simp only [Finset.prod_const]; exact Finset.prod_pow_eq_pow_sum _ _ _
  refine ⟨(Γ : ℚ) * Δ, by positivity, fun s => ?_⟩
  have key : ∀ α ∈ S s, ArithmeticCondition_416 ((Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n))
      (Real.exp (((∑ s, (S s).card : ℕ) + 1) * B₁) * Real.exp B₂ ^ (N * d)) := by
    intro α hα
    have hsplit : (Γ : ℚ) * Δ * (γ s α * ∏ n, g n ^ α n) =
        ((Γ : ℚ) * γ s α) * ∏ n, (((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n) := by
      have h : ∀ n, ((g n).den : ℚ) ^ (d - α n) * (((g n).den : ℚ) * g n) ^ α n =
          ((g n).den : ℚ) ^ d * g n ^ α n := by
        intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hd s α hα n)]
      simp_rw [h, Finset.prod_mul_distrib, hΔ]
      push_cast
      ring
    rw [hsplit]
    refine ArithmeticCondition_416.mul ?_ ?_
    · obtain ⟨Γ', hLe_67⟩ : (γ s α).den ∣ Γ :=
        (Finset.dvd_prod_of_mem _ hα).trans
          (Finset.dvd_prod_of_mem (fun s => ∏ α ∈ S s, (γ s α).den) (Finset.mem_univ s))
      have h1 : Γ' ≤ Γ := Nat.le_of_dvd hProdPosIdentity ⟨(γ s α).den, by rw [hLe_67, mul_comm]⟩
      have h2 : (Γ' : ℝ) ≤ Real.exp ((∑ s, (S s).card : ℕ) * B₁) := (by exact_mod_cast h1 : (Γ' : ℝ) ≤ Γ).trans hPullEqSubmoduleSystem
      have h3 : (Γ : ℚ) * γ s α = (Γ' : ℚ) * (((γ s α).den : ℚ) * γ s α) := by
        rw [hLe_67]; push_cast; ring
      rw [h3, add_mul, one_mul, Real.exp_add]
      exact ((ArithmeticCondition_416.natCast Γ').mono h2).mul ((denExp _).mono (Real.exp_le_exp.2 (hγ s α hα)))
    · have h : Real.exp B₂ ^ (N * d) = ∏ n : Fin N, (Real.exp B₂ ^ (d - α n) * Real.exp B₂ ^ α n) := by
        rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hd s α hα n), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
      rw [h]
      refine ArithmeticCondition_416.inlMemInr _ _ _ fun n _ => ?_
      exact (((ArithmeticCondition_416.natCast _).mono ((denLeExp _).trans (Real.exp_le_exp.2 (hg n)))).pow _).mul
        (((denExp _).mono (Real.exp_le_exp.2 (hg n))).pow _)
  have := ArithmeticCondition_416.mprInProof (S s) _ _ key
  rw [Finset.sum_const, nsmul_eq_mul] at this
  rwa [Finset.mul_sum]

section Kernel
attribute [local instance] Matrix.seminormedAddCommGroup

theorem mulVecDistinct_2 {ρ β : Type} [Fintype ρ] [Fintype β] (M : Matrix ρ β ℤ) (B T : ℝ) (hB : 0 ≤ B)
    (hM : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B) (hcard : Fintype.card ρ < Fintype.card β)
    (hsize : (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) ≤
      ((Fintype.card β : ℝ) - Fintype.card ρ) * T) :
    ∃ t : β → ℤ, t ≠ 0 ∧ M.mulVec t = 0 ∧ ∀ b, |(t b : ℝ)| ≤ Real.exp T := by
  classical
  have hβ : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hcard
  obtain ⟨b₀⟩ := Fintype.card_pos_iff.1 hβ
  have hpos : (0 : ℝ) < Fintype.card β := by exact_mod_cast hβ
  have hd : (0 : ℝ) < (Fintype.card β : ℝ) - Fintype.card ρ := by
    have : (Fintype.card ρ : ℝ) < Fintype.card β := by exact_mod_cast hcard
    linarith
  have hT : 0 ≤ T := by
    have hl : 0 ≤ Real.log (Fintype.card β) := Real.log_natCast_nonneg _
    have h0 : 0 ≤ (Fintype.card ρ : ℝ) * (Real.log (Fintype.card β) + B) := by positivity
    by_contra hT
    have : ((Fintype.card β : ℝ) - Fintype.card ρ) * T < 0 := mul_neg_of_pos_of_neg hd (lt_of_not_ge hT)
    linarith
  rcases Nat.eq_zero_or_pos (Fintype.card ρ) with hm | hm
  · have : IsEmpty ρ := Fintype.card_eq_zero_iff.1 hm
    refine ⟨Pi.single b₀ 1, fun h => by simpa using congrFun h b₀, funext fun e => isEmptyElim e, fun b => ?_⟩
    refine le_trans ?_ (Real.one_le_exp hT)
    by_cases hb : b = b₀
    · subst hb; simp
    · simp [hb]
  · obtain ⟨t, ht0Impl, flipCondition_12, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le M hcard hm
    refine ⟨t, ht0Impl, flipCondition_12, fun b => le_trans ?_ (le_trans hnorm ?_)⟩
    · have := norm_le_pi_norm t b
      rwa [Int.norm_eq_abs] at this
    · have hMaxEqMaxLe : max 1 ‖M‖ ≤ Real.exp B := max_le (Real.one_le_exp hB)
        ((Matrix.norm_le_iff (Real.exp_pos B).le).2 fun e b => by rw [Int.norm_eq_abs]; exact hM e b)
      calc _ ≤ ((Fintype.card β : ℝ) * Real.exp B) ^ ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ)) :=
            Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hMaxEqMaxLe hpos.le) (by positivity)
        _ = Real.exp ((Real.log (Fintype.card β) + B) *
              ((Fintype.card ρ : ℝ) / ((Fintype.card β : ℝ) - Fintype.card ρ))) := by
            rw [Real.rpow_def_of_pos (by positivity), Real.log_mul hpos.ne' (Real.exp_pos B).ne', Real.log_exp]
        _ ≤ Real.exp T := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc', div_le_iff₀ hd]
            linarith

end Kernel

def countImpl {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : ℕ := (List.ofFn a).count j

theorem finsuppLeCard {m r : ℕ} (a : Fin m → Fin r) (j : Fin r) : countImpl a j ≤ m := by
  unfold countImpl
  exact List.count_le_length.trans (le_of_eq (List.length_ofFn))

theorem commuteEnd {K : Type} [Field K] [CharZero K] {D₁ D₂ : Derivation ℚ K K} (h : ⁅D₁, D₂⁆ = 0) :
    Commute (D₁ : Module.End ℚ K) (D₂ : Module.End ℚ K) := by
  show (D₁ : Module.End ℚ K) * D₂ = D₂ * D₁
  refine LinearMap.ext fun x => ?_
  have := congrArg (fun D : Derivation ℚ K K => D x) h
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
  simpa [Module.End.mul_apply, sub_eq_zero] using this

theorem ofFnPermEq {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (hvImpl : ∀ a b, ⁅v a, v b⁆ = 0) {m m' : ℕ} (a : Fin m → Fin r) (a' : Fin m' → Fin r)
    (h : ∀ j, countImpl a j = countImpl a' j) : matrixNeNatAbs (v ∘ a) = matrixNeNatAbs (v ∘ a') := by
  have hp : (List.ofFn a).Perm (List.ofFn a') := List.perm_iff_count.2 h
  have e : ∀ {m : ℕ} (a : Fin m → Fin r),
      matrixNeNatAbs (v ∘ a) = ((List.ofFn a).map fun c => (v c : Module.End ℚ K)).prod := by
    intro m a; rw [List.map_ofFn]; rfl
  rw [e, e]
  refine (hp.map _).prod_eq' (List.pairwise_of_forall_mem_list fun x hx y hy => ?_)
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hy
  exact commuteEnd (hvImpl c c')

theorem mvPolynomialEqSupport_35 (values : DerivationValuationCondition) {𝒮 : UltrafilterTendstoTendstoCharZero} (X : FieldCharZeroCharZeroData 𝒮) {N : ℕ} (G : Fin N → X.K)
    (P : MvPolynomial (Fin N) X.κ) : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (X.ι (MvPolynomial.aeval G P)) =
      ∑ α ∈ P.support, 𝒮.𝔸.val i (X.ι (P.coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n := by
  classical
  obtain ⟨-, -, -, -, -, -, hComapAlgebraMap, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let w : Fin N ⊕ X.K → 𝒮.𝔸.L := Sum.elim (fun n => X.ι (G n)) X.ι
  let Φ : MvPolynomial (Fin N ⊕ X.K) ℤ :=
    ∑ α ∈ P.support, MvPolynomial.X (Sum.inr (P.coeff α : X.K)) * ∏ n, MvPolynomial.X (Sum.inl n) ^ α n
  have h2 : MvPolynomial.aeval G P = ∑ α ∈ P.support, (P.coeff α : X.K) * ∏ n, G n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have h1 : MvPolynomial.aeval w Φ = X.ι (MvPolynomial.aeval G P) := by
    rw [h2]
    simp [Φ, w, map_sum, map_mul, map_prod, map_pow]
  filter_upwards [hComapAlgebraMap _ w Φ] with i hi
  rw [← h1, hi]
  simp [Φ, w]

theorem exists_liftImpl (values : DerivationValuationCondition) (𝒮 : UltrafilterTendstoTendstoCharZero) {ρ β : Type} [Fintype ρ] [Fintype β]
    (z : ρ → β → 𝒮.𝔸.L) (k : ℕ)
    (h : ∀ᶠ i in 𝒮.U, ∃ s : β → ℤ, s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
      ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)) :
    ∃ y : β → 𝒮.𝔸.L, y ≠ 0 ∧ (∀ᶠ i in 𝒮.U, ∀ w b, elimPadicNorm w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ e, ∑ b, y b * z e b = 0 := by
  classical
  obtain ⟨logHeightLeNum, -, -, -, hinj, hsum, -, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : ℕ → (β → ℤ) → Prop := fun i s => s ≠ 0 ∧ (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (z e b) = 0) ∧
    ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i)
  let S : ℕ → β → ℤ := fun i => if hi : ∃ s, P i s then hi.choose else 0
  have hS : ∀ᶠ i in 𝒮.U, P i (S i) := h.mono fun i hi' => by
    have hi : ∃ s, P i s := hi'
    rw [show S i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  have hJImpl : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  have hy : ∀ b, ∃ y : 𝒮.𝔸.L, ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i y = S i b := fun b =>
    𝒮.𝔸.complete (fun i => (S i b : ℚ)) k (by
      filter_upwards [hS, hJImpl] with i hi hJi
      have := logBound_220 (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg k) hJi)) (hi.2.2 b)
      rwa [Real.log_exp] at this)
  choose y hy using hy
  have hy' : ∀ᶠ i in 𝒮.U, ∀ b, 𝒮.𝔸.val i (y b) = S i b := eventually_all.2 hy
  have hzeroImpl : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (logHeightLeNum 0).mono fun i hi => by simpa using hi
  refine ⟨y, fun hy0 => ?_, ?_, fun e => ?_⟩
  · have : ∀ᶠ _ in (𝒮.U : Filter ℕ), False := by
      filter_upwards [hS, hy', hzeroImpl] with i hi hyi h0
      apply hi.1
      funext b
      have := hyi b
      rw [hy0, Pi.zero_apply, h0] at this
      show S i b = 0
      exact_mod_cast this.symm
    exact this.exists.elim fun _ h => h
  · filter_upwards [hy', hS] with i hyi hi
    intro w b
    rw [hyi b]
    cases w with
    | none => simpa [elimPadicNorm, bound] using hi.2.2 b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (S i b)
      simp only [elimPadicNorm, bound, Option.elim]
      exact_mod_cast this
  · apply hinj
    filter_upwards [hsum β Finset.univ (fun b => y b * z e b), hy', hS, hzeroImpl,
      eventually_all.2 fun b => 𝒮.𝔸.val_mul (y b) (z e b)] with i h1 h2 h3 h4 h5
    rw [h1.1, h4]
    simp_rw [h5, h2]
    exact h3.2.1 e

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl

namespace Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.SiegelImpl

theorem liftCondition_51 : LiftCondition_19 := by
  intro values _ degree 𝒮 X r v t A transcendentalAlgebraMap_9 hcomm
  classical
  obtain ⟨N, C, G, hG⟩ := degree 𝒮 X r (r + 1) v t transcendentalAlgebraMap_9
  have hJ0Impl : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  choose cG rangeConst using fun n => 𝒮.𝔸.bounded (X.ι (G n))
  set RangeStepCondition_2 : ℝ := ∑ n, max 0 (cG n) with inclInProof_2
  have hSumNonnegIdentity_24 : 0 ≤ RangeStepCondition_2 := Finset.sum_nonneg fun n _ => le_max_left _ _
  have hCoeffEqBy : ∀ᶠ i in 𝒮.U, ∀ n, ht (𝒮.𝔸.val i (X.ι (G n))) ≤ RangeStepCondition_2 * 𝒮.J i := by
    filter_upwards [eventually_all.2 rangeConst, hJ0Impl] with i hi hJi n
    refine (hi n).trans (mul_le_mul_of_nonneg_right ?_ hJi)
    exact (le_max_right 0 (cG n)).trans
      (Finset.single_le_sum (f := fun n => max 0 (cG n)) (fun n _ => le_max_left _ _) (Finset.mem_univ n))
  set D : ℕ := C * (1 + A) with hD
  set C' : ℝ := 2 + N * RangeStepCondition_2 * D with hC'
  have hMaxEqLeMaxRight_5 : 0 ≤ C' := by rw [hC']; positivity
  set c : ℕ := ⌈C' + 2⌉₊ with hc
  have hcCImpl : C' + 2 ≤ c := Nat.le_ceil _
  set k : ℕ := A ^ r * c + 1 with hk
  have hk1Impl : 1 ≤ k := Nat.le_add_left 1 _
  have hValueEqZero_15 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hlt : (A * k) ^ r < k ^ (r + 1) := by
    have hc2Impl : 2 ≤ c := by
      have : (2 : ℝ) ≤ c := by linarith
      exact_mod_cast this
    have hCoefEqSumNonneg : A ^ r < k := by rw [hk]; nlinarith [Nat.zero_le (A ^ r)]
    have hMulNonneg : 0 < k ^ r := pow_pos (by omega) r
    rw [mul_pow, pow_succ]
    nlinarith
  let x : (Fin r → Fin (A * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j then
      matrixNeNatAbs (v ∘ h.choose.2) (existsSubalgebraAlgebraicIndependent t b) else 0
  have hx : ∀ m < A * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b, matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (A * k) := fun j => ⟨countImpl a j, (finsuppLeCard a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = matrixNeNatAbs (v ∘ h.choose.2) (existsSubalgebraAlgebraicIndependent t b) := by simp only [x, dite_eq_left h]
    rw [hxe, ofFnPermEq v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hP : ∀ e b, ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ D * k ∧ MvPolynomial.aeval G P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (A * k), (Fin m → Fin r), ∀ j, countImpl p.2 j = e j
    · obtain ⟨P, hNatDegreeLeN, hPe⟩ := hG k h.choose.1 h.choose.2 b
      refine ⟨P, hNatDegreeLeN.trans ?_, by rw [hPe]; simp only [x, dite_eq_left h]⟩
      have hm : (h.choose.1 : ℕ) < A * k := h.choose.1.2
      calc C * (k + h.choose.1) ≤ C * ((1 + A) * k) :=
            Nat.mul_le_mul_left C (by rw [add_mul, one_mul]; exact Nat.add_le_add_left hm.le k)
        _ = D * k := by rw [hD, mul_assoc]
    · exact ⟨0, by rw [MvPolynomial.totalDegree_zero]; exact Nat.zero_le _, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P hNatDegreeLeN hPe using hP
  let T : ℕ := ∑ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), (P s.1 s.2).support.card
  let ε : ℝ := 1 / ((T : ℝ) + 1)
  have hDivPosIdentity_2 : 0 < ε := div_pos one_pos (Nat.cast_add_one_pos T)
  have hcoefImpl : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k), ∀ α ∈ (P s.1 s.2).support,
      ht (𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) ≤ ε * 𝒮.J i :=
    eventually_all.2 fun s => (eventually_all_finset _).2 fun α _ =>
      (X.mem_iff _).1 ((P s.1 s.2).coeff α).2 ε hDivPosIdentity_2
  have hNatDegreeIdentity_22 : ∀ᶠ i in 𝒮.U, ∀ s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k),
      𝒮.𝔸.val i (X.ι (x s.1 s.2)) = ∑ α ∈ (P s.1 s.2).support,
        𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K)) * ∏ n, 𝒮.𝔸.val i (X.ι (G n)) ^ α n :=
    eventually_all.2 fun s => by rw [← hPe s.1 s.2]; exact mvPolynomialEqSupport_35 values X G _
  have hLogEqTendsto : ∀ᶠ i in 𝒮.U, (T : ℝ) + (r + 1) * Real.log k ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop _
  have hcardTImpl : ∀ e b, (P e b).support.card ≤ T := fun e b =>
    Finset.single_le_sum (f := fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (e, b))
  have aevalElim_16 : ∀ᶠ i in 𝒮.U, ∃ s : (Fin (r + 1) → Fin k) → ℤ, s ≠ 0 ∧
      (∀ e, ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0) ∧ ∀ b, |(s b : ℝ)| ≤ Real.exp (k * 𝒮.J i) := by
    filter_upwards [hcoefImpl, hNatDegreeIdentity_22, hCoeffEqBy, hJ0Impl, hLogEqTendsto] with i hci hviImpl hgi hJi hJb
    have hLogEqMulNonneg : 0 ≤ ((r : ℝ) + 1) * Real.log k := mul_nonneg (by positivity) (Real.log_natCast_nonneg k)
    have hIdealIdentity : (T : ℝ) ≤ 𝒮.J i := by linarith
    obtain ⟨Q, hQ, hAevalEqHmono⟩ := aevalIdentity_49 (fun s : (Fin r → Fin (A * k)) × (Fin (r + 1) → Fin k) => (P s.1 s.2).support)
      (fun s α => 𝒮.𝔸.val i (X.ι ((P s.1 s.2).coeff α : X.K))) (fun n => 𝒮.𝔸.val i (X.ι (G n))) (D * k)
      (ε * 𝒮.J i) (RangeStepCondition_2 * 𝒮.J i)
      (fun s α hα n => (MvPolynomial.monomial_le_degreeOf n hα).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ n).trans (hNatDegreeLeN s.1 s.2))) hci hgi
    have hbound : ∀ a T' : ℕ, a ≤ T' → (T' : ℝ) ≤ 𝒮.J i → ε = 1 / ((T' : ℝ) + 1) →
        (a : ℝ) * (Real.exp (((T' : ℝ) + 1) * (ε * 𝒮.J i)) * Real.exp (RangeStepCondition_2 * 𝒮.J i) ^ (N * (D * k))) ≤
          Real.exp (C' * k * 𝒮.J i) := by
      intro a T' haTImpl hMulEqMatrix_9 hMulEqLog_4
      have coefficientNormInProof : (T' : ℝ) + 1 ≠ 0 := by positivity
      have hAddEqFieldSimp : ((T' : ℝ) + 1) * (ε * 𝒮.J i) = 𝒮.J i := by rw [hMulEqLog_4]; field_simp
      have hcard : (a : ℝ) ≤ Real.exp (𝒮.J i) := by
        have : (a : ℝ) ≤ T' := by exact_mod_cast haTImpl
        linarith [Real.add_one_le_exp (𝒮.J i)]
      rw [hAddEqFieldSimp, ← Real.exp_nat_mul]
      calc (a : ℝ) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (RangeStepCondition_2 * 𝒮.J i)))
          ≤ Real.exp (𝒮.J i) * (Real.exp (𝒮.J i) * Real.exp (((N * (D * k) : ℕ) : ℝ) * (RangeStepCondition_2 * 𝒮.J i))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Real.exp ((2 + N * D * k * RangeStepCondition_2) * 𝒮.J i) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
        _ ≤ Real.exp (C' * k * 𝒮.J i) := by
            refine Real.exp_le_exp.2 ?_
            rw [hC']
            nlinarith [mul_nonneg (sub_nonneg.2 hValueEqZero_15) hJi]
    let M : Matrix (Fin r → Fin (A * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hAevalEqHmono (e, b)).choose
    have hENNRealIdentity : ∀ e b, (M e b : ℚ) = Q * 𝒮.𝔸.val i (X.ι (x e b)) := fun e b =>
      (hAevalEqHmono (e, b)).choose_spec.1.trans (congrArg (fun u => Q * u) (hviImpl (e, b)).symm)
    have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp (C' * k * 𝒮.J i) := fun e b =>
      (hAevalEqHmono (e, b)).choose_spec.2.trans (hbound (P e b).support.card T (hcardTImpl e b) hIdealIdentity rfl)
    have hsize : (((A * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + C' * k * 𝒮.J i) ≤
        (((k ^ (r + 1) : ℕ) : ℝ) - ((A * k) ^ r : ℕ)) * (k * 𝒮.J i) := by
      have realInProof_40 : (k : ℝ) = (A : ℝ) ^ r * c + 1 := by rw [hk]; push_cast; ring
      have hMatrixBound : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) - ((A : ℝ) * k) ^ r * (C' + 1) =
          (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        linear_combination ((k : ℝ) ^ r) * realInProof_40
      have hsecImpl : 0 ≤ (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) := by
        have : 0 ≤ (c : ℝ) - C' - 2 := by linarith
        positivity
      have hKLeJ : 0 ≤ (k : ℝ) * 𝒮.J i := mul_nonneg (Nat.cast_nonneg k) hJi
      have hm0 : 0 ≤ ((A : ℝ) * k) ^ r := by positivity
      have hLogIdentity_9 : ((r : ℝ) + 1) * Real.log k ≤ k * 𝒮.J i := by nlinarith
      have key : ((k : ℝ) ^ (r + 1) - ((A : ℝ) * k) ^ r) * (k * 𝒮.J i) =
          ((A : ℝ) * k) ^ r * (C' + 1) * (k * 𝒮.J i) + (k : ℝ) ^ r * ((A : ℝ) ^ r * (c - C' - 2) + 1) * (k * 𝒮.J i) := by
        linear_combination ((k : ℝ) * 𝒮.J i) * hMatrixBound
      push_cast
      rw [Real.log_pow, key]
      push_cast
      nlinarith [mul_nonneg hsecImpl hKLeJ, mul_le_mul_of_nonneg_left hLogIdentity_9 hm0]
    have hMultisetIdentity_2 : Fintype.card (Fin r → Fin (A * k)) = (A * k) ^ r := by simp
    have hCardIdentity_24 : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
    obtain ⟨s, hs0, hMs, hsbImpl⟩ := mulVecDistinct_2 M (C' * k * 𝒮.J i) (k * 𝒮.J i)
      (mul_nonneg (mul_nonneg hMaxEqLeMaxRight_5 (Nat.cast_nonneg k)) hJi) hMb
      (by rw [hMultisetIdentity_2, hCardIdentity_24]; exact hlt) (by rw [hMultisetIdentity_2, hCardIdentity_24]; exact hsize)
    refine ⟨s, hs0, fun e => ?_, hsbImpl⟩
    have h := congrFun hMs e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Q * ∑ b, (s b : ℚ) * 𝒮.𝔸.val i (X.ι (x e b)) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * s b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [hENNRealIdentity]
      ring
    exact (mul_eq_zero.1 h').resolve_left hQ
  obtain ⟨y, hy0, hysImpl, hyeq⟩ := exists_liftImpl values 𝒮 (fun e b => X.ι (x e b)) k aevalElim_16
  refine ⟨k, y, hy0, hysImpl, fun m hm a => ?_⟩
  obtain ⟨e, he⟩ := hx m hm a
  rw [show (∑ b, y b * X.ι (matrixNeNatAbs (v ∘ a) (existsSubalgebraAlgebraicIndependent t b))) = ∑ b, y b * X.ι (x e b) from
    Finset.sum_congr rfl fun b _ => by rw [he b]]
  exact hyeq e

end Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData
