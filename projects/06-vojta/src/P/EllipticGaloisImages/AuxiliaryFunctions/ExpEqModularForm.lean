module
public import P.EllipticGaloisImages.AuxiliaryFunctions.MatrixZModDetLe

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : matrixZMod_2 p → matrixZMod_2 p → ℍ → ℂ} {ψ : matrixZMod_2 p}

private theorem normLtOne_13 {w : ℂ} (hw : ‖w‖ < 1) (n : ℕ) : ‖w ^ (n + 1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hw (Nat.succ_ne_zero n)

private theorem powNeZero_11 {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ < 1) (n : ℕ) :
    1 - u * w ^ (n + 1) ≠ 0 := by
  intro h
  have h' : ‖u * w ^ (n + 1)‖ < 1 := by
    rw [norm_mul, hu, one_mul]
    exact normLtOne_13 hw n
  rw [← sub_eq_zero.mp h, norm_one] at h'
  exact lt_irrefl _ h'

private theorem summableGtLog_7 {w : ℂ} (hw : ‖w‖ < 1) :
    Summable fun n : ℕ => Complex.log (1 - w ^ (n + 1)) := by
  have h : Summable fun n : ℕ => -w ^ (n + 1) := by
    refine Summable.of_norm ?_
    simpa [norm_pow] using
      (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
  simpa [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable h

private theorem expEqProd {w : ℂ} (hw : ‖w‖ < 1) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - w ^ (n + 1))) = ∏' n : ℕ, (1 - w ^ (n + 1)) :=
  Complex.cexp_tsum_eq_tprod
    (fun n => by simpa using powNeZero_11 (u := 1) norm_one hw n)
    (summableGtLog_7 hw)

private theorem modularFormEqQParam_2 (z : ℍ) :
    ModularForm.discriminant z = qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [ModularForm.discriminant_eq_q_prod,
    ← (ModularForm.multipliable_one_sub_pow (norm_qParam_lt_one one_pos z.2)).tprod_pow]

private theorem modularFormEqQParam {z : ℂ} (hz : 0 < z.im) :
    ModularForm.discriminant (ofComplex z) =
      qParam 1 z * (∏' n : ℕ, (1 - qParam 1 z ^ (n + 1))) ^ 24 := by
  rw [modularFormEqQParam_2, ofComplex_apply_of_im_pos hz]

private theorem periodicIdentity (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem qParamIdentity_4 (z : ℂ) : qParam 1 ((p : ℂ) * z) = qParam p z ^ (p ^ 2) := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private theorem qParamEqZMod (z : ℂ) (κ : ZMod p) :
    qParam 1 ((z + (κ.val : ℂ)) / p) = ZMod.stdAddChar κ * qParam p z := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  simp only [qParam, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem zModEqPow_4 (u : ℂ) :
    ∏ b : ZMod p, (1 - ZMod.stdAddChar b * u) = 1 - u ^ p := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hζ := Complex.isPrimitiveRoot_exp p hp.ne'
  have key := hζ.pow_sub_pow_eq_prod_sub_mul (1 : ℂ) u hp
  rw [one_pow] at key
  have himgImpl : Finset.univ.image (fun b : ZMod p => ZMod.stdAddChar b) =
      Polynomial.nthRootsFinset p (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨b, rfl⟩ := hx
      rw [Polynomial.mem_nthRootsFinset hp, ← AddChar.map_nsmul_eq_pow]
      simp [nsmul_eq_mul]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injective _ ZMod.injective_stdAddChar,
        Finset.card_univ, ZMod.card]
  rw [key, ← himgImpl, Finset.prod_image fun a _ b _ h => ZMod.injective_stdAddChar h]

private theorem hasSumGtZMod {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) :
    HasSum (fun x : ℕ × ZMod p => (if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hg : Function.Injective fun n : ℕ => (n, ((n : ZMod p) + 1) * κ) :=
    fun _ _ h => (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (summableGtLog_7 hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, ↓reduceIte, one_mul]
    rw [mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    push_cast
    ring_nf
  · intro x hx
    split_ifs with h
    · exact absurd ⟨x.1, Prod.ext rfl h.symm⟩ hx
    · exact zero_mul _

private theorem addIdentity_552 (n : ℕ) : p * n + (p - 1) + 1 = p * (n + 1) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [add_assoc, Nat.sub_add_cancel hp]
  ring

private theorem injectiveGtAdd_2 : Function.Injective fun n : ℕ => p * n + (p - 1) :=
  fun _ _ h => Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (Nat.add_right_cancel h)

private theorem addEqA_5 {a : ℕ} (ha : (a : ZMod p) + 1 = 0) :
    ∃ n, p * n + (p - 1) = a := by
  rw [← Nat.cast_succ, ZMod.natCast_eq_zero_iff] at ha
  obtain ⟨m, hm⟩ := ha
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at hm
      exact absurd hm (Nat.succ_ne_zero a)
    · exact h
  refine ⟨m - 1, ?_⟩
  have h := addIdentity_552 (p := p) (m - 1)
  rw [Nat.sub_add_cancel hm1, ← hm] at h
  omega

private theorem zModEqZero_11 (n : ℕ) : ((p * n + (p - 1) : ℕ) : ZMod p) + 1 = 0 := by
  rw [← Nat.cast_add_one, addIdentity_552, Nat.cast_mul, ZMod.natCast_self, zero_mul]

private theorem hasSumGtZMod_2 {T : ℂ} (hT : ‖T‖ < 1) :
    HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hg : Function.Injective fun n : ℕ => (p * n + (p - 1), (0 : ZMod p)) :=
    fun _ _ h => injectiveGtAdd_2 (Prod.ext_iff.mp h).1
  rw [← hg.hasSum_iff]
  · convert (summableGtLog_7 hw).hasSum using 1
    funext n
    simp only [Function.comp_apply, zModEqZero_11, and_self, ↓reduceIte, one_mul,
      AddChar.map_zero_eq_one]
    rw [← pow_mul, addIdentity_552]
  · intro x hx
    split_ifs with h
    · obtain ⟨n, hn⟩ := addEqA_5 h.1
      exact absurd ⟨n, Prod.ext hn h.2.symm⟩ hx
    · exact zero_mul _

private theorem hasSumEqProd {T : ℂ} (hT : ‖T‖ < 1) :
    ∃ S, HasSum (fun x : ℕ × ZMod p => (if (x.1 : ZMod p) + 1 = 0 then 1 else 0) *
        Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) S ∧
      Complex.exp S = ∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT hp
  have hnorm : ∀ b : ZMod p, ‖ZMod.stdAddChar b‖ = 1 := fun b => by
    rw [ZMod.stdAddChar_apply]
    simp
  set h : ℕ × ZMod p → ℂ := fun x => Complex.log (1 - ZMod.stdAddChar x.2 * (T ^ p) ^ (x.1 + 1))
    with h_def
  have hsum : Summable h := by
    have h1 : Summable fun x : ℕ × ZMod p => -(T ^ p) ^ (x.1 + 1) * ZMod.stdAddChar x.2 := by
      refine summable_mul_of_summable_norm (f := fun n : ℕ => -(T ^ p) ^ (n + 1))
        (g := fun b : ZMod p => ZMod.stdAddChar b) ?_ Summable.of_finite
      simpa [norm_pow] using
        (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hw)
    refine (Complex.summable_log_one_add_of_summable h1).congr fun x => ?_
    simp only [h_def]
    ring_nf
  refine ⟨∑' x, h x, ?_, ?_⟩
  · have hg : Function.Injective fun x : ℕ × ZMod p => (p * x.1 + (p - 1), x.2) :=
      fun a b e => Prod.ext (injectiveGtAdd_2 (Prod.ext_iff.mp e).1) (Prod.ext_iff.mp e).2
    rw [← hg.hasSum_iff]
    · convert hsum.hasSum using 1
      funext x
      simp only [Function.comp_apply, zModEqZero_11, ↓reduceIte, one_mul, h_def]
      rw [← pow_mul, addIdentity_552]
    · intro x hx
      split_ifs with h1
      · obtain ⟨n, hn⟩ := addEqA_5 h1
        exact absurd ⟨(n, x.2), Prod.ext hn rfl⟩ hx
      · exact zero_mul _
  · have hSLeUniv := hsum.hasSum.prod_fiberwise fun n => hasSum_fintype fun b => h (n, b)
    have hprodImpl : HasProd (fun n : ℕ => 1 - (T ^ (p ^ 2)) ^ (n + 1)) (Complex.exp (∑' x, h x)) := by
      convert hSLeUniv.cexp using 1
      funext n
      simp only [Function.comp_apply, h_def, Complex.exp_sum]
      rw [Finset.prod_congr rfl fun b _ => Complex.exp_log (powNeZero_11 (hnorm b) hw n),
        zModEqPow_4, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 2
      ring
    exact hprodImpl.tprod_eq.symm

private theorem expEqZMod {T : ℂ} (hT : ‖T‖ < 1) (κ : ZMod p) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if x.2 = ((x.1 : ZMod p) + 1) * κ then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (ZMod.stdAddChar κ * T) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw : ‖ZMod.stdAddChar κ * T‖ < 1 := by
    rw [norm_mul, ZMod.stdAddChar_apply]
    simpa using hT
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (∑' n : ℕ, Complex.log (1 - (ZMod.stdAddChar κ * T) ^ (n + 1)) +
        ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert (((hasSumGtZMod hT κ).add (hasSumGtZMod_2 hT)).mul_left (N₀ : ℂ)).add
      ((hasSumGtZMod_2 hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← expEqProd hw, ← expEqProd hw',
    ← Complex.exp_add, ← Complex.exp_nat_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem expEqProd_3 {T : ℂ} (hT : ‖T‖ < 1) (e : ℕ × ZMod p → ℤ) (k : ℤ)
    (he : ∀ x, (e x : ℂ) = N₀ * ((if (x.1 : ZMod p) + 1 = 0 then 1 else 0) +
      (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) +
      k * (if (x.1 : ZMod p) + 1 = 0 ∧ x.2 = 0 then 1 else 0)) :
    Complex.exp (24 * ∑' x : ℕ × ZMod p,
        (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1))) =
      ((∏' n : ℕ, (1 - (T ^ (p ^ 2)) ^ (n + 1))) *
        ∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ (24 * N₀) *
        ((∏' n : ℕ, (1 - (T ^ p) ^ (n + 1))) ^ 24) ^ k := by
  have hw' : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT (Fact.out : p.Prime).ne_zero
  obtain ⟨S, hS, hPowEqBy_79⟩ := hasSumEqProd (p := p) hT
  have hs : HasSum (fun x : ℕ × ZMod p =>
      (e x : ℂ) * Complex.log (1 - ZMod.stdAddChar x.2 * T ^ (x.1 + 1)))
      (N₀ * (S + ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) +
        k * ∑' n : ℕ, Complex.log (1 - (T ^ p) ^ (n + 1))) := by
    convert ((hS.add (hasSumGtZMod_2 hT)).mul_left (N₀ : ℂ)).add
      ((hasSumGtZMod_2 hT).mul_left (k : ℂ)) using 1
    funext x
    rw [he x]
    ring
  rw [hs.tsum_eq, ← hPowEqBy_79, ← expEqProd hw', ← Complex.exp_add,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem detEqZero_4 (a : ℤ) (b : ZMod p) : (matrixZMod_4 a b 0).det = 0 := by
  simp [matrixZMod_4, Matrix.det_fin_two]

private theorem detEqZero_5 (b : ZMod p) (d : ℤ) : (matrixZMod_4 0 b d).det = 0 := by
  simp [matrixZMod_4, Matrix.det_fin_two]

private theorem zModIdentity_181 (a : ℤ) (b : ZMod p) (d : ℤ) (ψ : matrixZMod_2 p) :
    zMod_12 (matrixZMod_4 a b d) ψ = (a : ZMod p) * ψ 1 1 - b * ψ 1 0 + (d : ZMod p) * ψ 0 0 := by
  simp [zMod_12, matrixZMod_4, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ring

private theorem zModIff_9 (a : ℤ) (b : ZMod p) (d : ℤ) :
    matrixZMod_4 a b d = 0 ↔ (a : ZMod p) = 0 ∧ b = 0 ∧ (d : ZMod p) = 0 := by
  rw [← Matrix.ext_iff]
  simp [matrixZMod_4, Fin.forall_fin_two, and_assoc]

private theorem coeffIdentity_5 (h0 : ∀ X : matrixZMod_2 p, X.det = 0 → X ≠ 0 →
      c ψ 0 X = if zMod_12 X ψ = 0 then N₀ else 0)
    {X : matrixZMod_2 p} (hX : X.det = 0) {P Q : Prop} [Decidable P] [Decidable Q]
    (hP : zMod_12 X ψ = 0 ↔ P) (hQ : X = 0 ↔ Q) :
    (c ψ 0 X : ℂ) = N₀ * ((if P then 1 else 0) + (if Q then 1 else 0)) +
      (c ψ 0 0 - 2 * N₀ : ℤ) * (if Q then 1 else 0) := by
  by_cases hq : Q
  · obtain rfl := hQ.2 hq
    have hp : P := hP.1 (by simp [zMod_12])
    simp only [hp, hq, ↓reduceIte]
    push_cast
    ring
  · rw [h0 X hX (mt hQ.1 hq)]
    by_cases hp : P <;> simp [hp, hq, hP]

omit [Fact p.Prime] in
private theorem powIdentity_416 {z T E₁ E₂ : ℂ} {N : ℕ} (hz : z ^ N = 1) :
    (E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p)) = (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N := by
  rw [show (z * T * E₁ ^ 24 * (T ^ p * E₂ ^ 24)) ^ N =
      z ^ N * ((E₁ * E₂) ^ (24 * N) * T ^ (N * (1 + p))) by ring, hz, one_mul]

theorem DetModularGroupCondition.expEqModularForm (H : DetModularGroupCondition t N₀ m₀ c F) (ht : t ≠ 0) (hψ : ψ.det = t)
    (k : Fin 2) (τ : ℍ) :
    Complex.exp (24 * zModMatrixZMod k c ψ τ) * qParam p τ ^ (N₀ * (corollariesInProof_8 ψ + p)) =
      (modularFormDiscriminant_4 k ψ τ * ModularForm.discriminant τ) ^ N₀ *
        (ModularForm.discriminant τ / qParam p τ ^ p) ^ (c ψ 0 0 - 2 * N₀) := by
  have hdvd : p ∣ N₀ := H.matrixZModDetLe.1
  obtain ⟨-, -, hallImpl⟩ := H
  obtain ⟨-, -, -, -, -, h0, -⟩ := hallImpl ψ hψ
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hT : ‖qParam p (τ : ℂ)‖ < 1 := norm_qParam_lt_one hp0 τ.2
  have hΔ : ModularForm.discriminant τ = qParam p (τ : ℂ) ^ p *
      (∏' n : ℕ, (1 - (qParam p (τ : ℂ) ^ p) ^ (n + 1))) ^ 24 := by
    rw [modularFormEqQParam_2, periodicIdentity (p := p)]
  rw [(div_eq_iff (pow_ne_zero p (qParam_ne_zero _))).2 (hΔ.trans (mul_comm _ _))]
  have hdetImpl : ψ 0 0 * ψ 1 1 - ψ 0 1 * ψ 1 0 = t := by rw [← hψ, Matrix.det_fin_two]
  have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  have ha : ∀ x : ℕ × ZMod p, (((x.1 + 1 : ℕ) : ℤ) : ZMod p) = (x.1 : ZMod p) + 1 := fun x => by
    rw [Int.cast_natCast, Nat.cast_succ]
  unfold zModMatrixZMod modularFormDiscriminant_4 corollariesInProof_8
  by_cases h10Impl : ψ 1 0 = 0
  · have h00Impl : ψ 0 0 ≠ 0 := fun h => ht (by rw [← hdetImpl, h, h10Impl]; ring)
    have h11Impl : ψ 1 1 ≠ 0 := fun h => ht (by rw [← hdetImpl, h, h10Impl]; ring)
    have himImpl : 0 < ((p : ℂ) * τ).im := by simpa using mul_pos hp0 τ.im_pos
    simp only [h10Impl, ↓reduceIte]
    rw [expEqProd_3 hT _ (c ψ 0 0 - 2 * N₀) ?_, modularFormEqQParam himImpl,
      qParamIdentity_4, hΔ, mul_right_comm]
    · congr 1
      ring
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine coeffIdentity_5 h0 (detEqZero_4 _ _) ?_ ?_
        · rw [zModIdentity_181, ha, Int.cast_zero, h10Impl]
          simp [h11Impl]
        · rw [zModIff_9, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine coeffIdentity_5 h0 (detEqZero_5 _ _) ?_ ?_
        · rw [zModIdentity_181, Int.cast_neg, ha, Int.cast_zero, h10Impl, zero_mul, mul_zero, sub_zero,
            zero_add, neg_mul, neg_eq_zero, mul_eq_zero, or_iff_left h00Impl]
        · rw [zModIff_9, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩
  · have hz : ∀ κ : ZMod p, ZMod.stdAddChar κ ^ N₀ = 1 := fun κ => by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff N₀ p).mpr hdvd,
        zero_mul, AddChar.map_zero_eq_one]
    simp only [h10Impl, ↓reduceIte]
    have himImpl : 0 < (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) /
        p).im := by
      rw [Complex.div_natCast_im, Complex.add_im, Complex.natCast_im, add_zero]
      exact div_pos τ.2 hp0
    rw [expEqZMod hT (if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0) _
      (c ψ 0 0 - 2 * N₀) ?_, modularFormEqQParam himImpl, qParamEqZMod, hΔ, mul_right_comm,
      powIdentity_416 (hz _)]
    · intro x
      rcases hk with rfl | rfl
      · simp only [↓reduceIte]
        refine coeffIdentity_5 h0 (detEqZero_4 _ _) ?_ ?_
        · rw [zModIdentity_181, ha, Int.cast_zero, mul_div_assoc', eq_div_iff h10Impl]
          constructor <;> intro h <;> linear_combination -h
        · rw [zModIff_9, ha, Int.cast_zero]
          simp
      · simp only [h1, ↓reduceIte]
        refine coeffIdentity_5 h0 (detEqZero_5 _ _) ?_ ?_
        · rw [zModIdentity_181, Int.cast_neg, ha, Int.cast_zero, mul_div_assoc', eq_div_iff h10Impl]
          constructor <;> intro h <;> linear_combination -h
        · rw [zModIff_9, Int.cast_neg, ha, Int.cast_zero, neg_eq_zero]
          exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨rfl, h.2, h.1⟩⟩

end Corollaries
