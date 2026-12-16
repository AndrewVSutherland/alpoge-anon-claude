module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition

@[expose] public section

namespace Corollaries

open Complex Finset Matrix Real

namespace CorollariesCondition_12

def stdAddCharInProof_2 (a : ZMod 3) : ℤ := ![0, 1, -1] a

def stdAddCharInProof_7 (u : Fin 3 → ZMod 3) : ℤ :=
  if u 0 + u 1 + u 2 = 0 ∧ u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 2 then stdAddCharInProof_2 (u 0 - u 1) else 0

def stdAddCharInProof (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, -1, 0, 1] a

def stdAddCharInProof_9 (a : ZMod 8) : ℤ := ![0, 1, 0, -1, 0, 1, 0, -1] a

def stdAddCharInProof_6 (c : ZMod 8) : ℤ := ![1, 0, 1, 0, -1, 0, -1, 0] c

def zMod_241 (a : ZMod 8) : ZMod 16 := ![0, 1, 4, 9, 0, 9, 4, 1] a

def stdAddCharInProof_8 (a b c : ZMod 8) : ℤ :=
  stdAddCharInProof a * if c = 0 ∨ c = 4 then stdAddCharInProof_6 c else stdAddCharInProof_9 a * stdAddCharInProof_9 b * stdAddCharInProof_6 c

def zModZMod_4 (n : ℕ) (w : Fin 3 → ZMod 8) : ℤ :=
  if 4 * (w 0 + w 1 + w 2) = 0 ∧
      zMod_241 (w 0) + zMod_241 (w 1) + zMod_241 (w 2) = 2 * (n : ZMod 16) then
    if 4 * w 2 = 0 then stdAddCharInProof_8 (w 0) (w 1) (w 2)
    else if 4 * w 0 = 0 then stdAddCharInProof_8 (w 1) (w 2) (w 0) else stdAddCharInProof_8 (w 2) (w 0) (w 1)
  else 0

def zMod_205 (n : ℕ) (v : Fin 3 → ℤ) : ℤ :=
  stdAddCharInProof_7 (fun i => (v i : ZMod 3)) * zModZMod_4 n (fun i => (v i : ZMod 8))

def logEqExp (c : Fin 6) (a : ZMod 8) : ℤ :=
  ![![0, 1, 0, -1, 0, -1, 0, 1], ![0, 1, 0, 1, 0, -1, 0, -1], ![0, 1, 0, -1, 0, 1, 0, -1],
    ![0, 1, 0, 1, 0, 1, 0, 1], ![1, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, -1, 0]] c a

def stdAddCharInProof_5 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

def zMod_75 : Fin 6 → ZMod 8 := ![1, 1, 2, 0, 1, 1]

def searchProcedure_3 (n : ℕ) (j : Fin 6) (i : Fin 3) : Fin 6 :=
  if n = 1 ∨ n = 13 then ![![4, 0, 3], ![4, 3, 0], ![3, 4, 0], ![0, 4, 3], ![0, 3, 4], ![3, 0, 4]] j i
  else ![![5, 1, 2], ![5, 2, 1], ![2, 5, 1], ![1, 5, 2], ![1, 2, 5], ![2, 1, 5]] j i

def stdAddCharInProof_3 (n : ℕ) (j : Fin 6) : ℤ := if (n = 7 ∨ n = 13) ∧ j.val % 2 = 1 then -1 else 1

def stdAddCharInProof_4 (n : ℕ) : ℤ := if n = 1 ∨ n = 19 then 1 else -1

theorem finCasesExacts_4 {α : Type*} (w : Fin 3 → α) : ![w 0, w 1, w 2] = w := by
  ext i; fin_cases i <;> rfl

theorem powIdentity_1077 (a b c : ZMod 3) :
    stdAddCharInProof_7 ![a, b, c] ^ 2 = if a + b + c = 0 ∧ a ^ 2 + b ^ 2 + c ^ 2 = 2 then 1 else 0 := by
  revert a b c; decide +kernel

theorem powEqZMod_9 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    zModZMod_4 n ![a, b, c] ^ 2 = if 4 * (a + b + c) = 0 ∧
      zMod_241 a + zMod_241 b + zMod_241 c = 2 * (n : ZMod 16) then 1 else 0 := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem zModEqPow_18 (r : ZMod 16) : zMod_241 (r.val : ZMod 8) = r ^ 2 := by
  revert r; decide +kernel

theorem zModIdentity_212 (z : ℤ) : zMod_241 (z : ZMod 8) = ((z ^ 2 : ℤ) : ZMod 16) := by
  have h : (((z : ZMod 16).cast : ZMod 8)) = (z : ZMod 8) := ZMod.cast_intCast (by norm_num) z
  rw [ZMod.cast_eq_val] at h
  rw [← h, zModEqPow_18]; push_cast; rfl

theorem mulEqSearchProcedure {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    2 * zModZMod_4 n ![a, b, c] = ∑ j, stdAddCharInProof_3 n j * ∏ i, logEqExp (searchProcedure_3 n j i) (![a, b, c] i) := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem searchProcedureEqMul {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (a b c : ZMod 8) :
    ∑ j, stdAddCharInProof_3 n j * ∏ i, logEqExp (stdAddCharInProof_5 (searchProcedure_3 n j i)) (![a, b, c] i) =
      2 * stdAddCharInProof_4 n * zModZMod_4 n ![a, b, c] := by
  revert a b c; rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem univIdentity_69 (c : Fin 6) (s x : ZMod 8) (hs : s ^ 2 = 1) (k : ZMod 8) :
    (∑ a ∈ univ.filter (fun a => s * x * a = k + 4), logEqExp c a) -
        logEqExp (stdAddCharInProof_5 c) x * ∑ a ∈ univ.filter (fun a => s * zMod_75 c * a = k + 4), logEqExp c a =
      (∑ a ∈ univ.filter (fun a => s * x * a = k), logEqExp c a) -
        logEqExp (stdAddCharInProof_5 c) x * ∑ a ∈ univ.filter (fun a => s * zMod_75 c * a = k), logEqExp c a := by
  revert c s x k; decide +kernel

theorem univIdentity_96 (t a b c : ZMod 3) (ht : t ≠ 0) (k : ZMod 3) :
    (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = k),
        stdAddCharInProof_7 ![u.1, u.2.1, u.2.2]) - stdAddCharInProof_7 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = k),
          stdAddCharInProof_7 ![u.1, u.2.1, u.2.2] =
      (∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (a * u.1 + b * u.2.1 + c * u.2.2) = 0),
        stdAddCharInProof_7 ![u.1, u.2.1, u.2.2]) - stdAddCharInProof_7 ![a, b, c] *
        ∑ u ∈ univ.filter (fun u : ZMod 3 × ZMod 3 × ZMod 3 => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2) = 0),
          stdAddCharInProof_7 ![u.1, u.2.1, u.2.2] := by
  revert t a b c k; decide +kernel

theorem aEqB_138 : ∀ a b : Fin 24, ((a : ℕ) : ZMod 3) = ((b : ℕ) : ZMod 3) →
    ((a : ℕ) : ZMod 8) = ((b : ℕ) : ZMod 8) → a = b := by
  decide +kernel

theorem zModIdentity_292 (n : ℕ) (v w : Fin 3 → ℤ) : zMod_205 n (v + 24 • w) = zMod_205 n v := by
  have h3 : (24 : ZMod 3) = 0 := by decide
  have h8Impl : (24 : ZMod 8) = 0 := by decide
  simp [zMod_205, h3, h8Impl]

theorem zModEqZMOD {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (v : Fin 3 → ℤ) :
    zMod_205 n v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0 := by
  have e3Impl : stdAddCharInProof_7 (fun i => (v i : ZMod 3)) ^ 2 = _ := powIdentity_1077 (v 0) (v 1) (v 2)
  have e8 : zModZMod_4 n (fun i => (v i : ZMod 8)) ^ 2 = _ := powEqZMod_9 hn (v 0) (v 1) (v 2)
  have i1Impl := ZMod.intCast_eq_intCast_iff' (v 0 + v 1 + v 2) 0 3
  have i2Impl := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) 2 3
  have i3Impl := ZMod.intCast_eq_intCast_iff' (4 * (v 0 + v 1 + v 2)) 0 8
  have i4Impl := ZMod.intCast_eq_intCast_iff' (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) (2 * n) 16
  push_cast at i1Impl i2Impl i3Impl i4Impl
  rw [zMod_205, mul_pow, e3Impl, e8, zModIdentity_212, zModIdentity_212, zModIdentity_212]
  push_cast
  simp only [i1Impl, i2Impl, i3Impl, i4Impl]
  have hq : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by simp [dotProduct, Fin.sum_univ_three, sq]
  rw [hq, Fin.sum_univ_three]
  unfold Int.ModEq
  generalize v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = q
  generalize v 0 + v 1 + v 2 = s
  rcases hn with rfl | rfl | rfl | rfl <;> split_ifs <;> omega

theorem zModEqUniv {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m] (f : ι → ℤ) (e : ι → ZMod m) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) =
      ∑ k, ((∑ i ∈ univ.filter (fun i => e i = k), f i : ℤ) : ℂ) * ZMod.stdAddChar k := by
  rw [← Finset.sum_fiberwise univ e]
  refine sum_congr rfl fun k _ => ?_
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]

theorem zModEqZero_27 (d : ZMod 8 → ℤ) (hd : ∀ k, d (k + 4) = d k) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h4 : (ZMod.stdAddChar (4 : ZMod 8) : ℂ) = -1 := by
    rw [ZMod.stdAddChar_apply, show (4 : ZMod 8) = ((4 : ℤ) : ZMod 8) by norm_num, ZMod.toCircle_intCast,
      show 2 * (π : ℂ) * I * ((4 : ℤ) : ℂ) / ((8 : ℕ) : ℂ) = π * I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  have h := Fintype.sum_equiv (Equiv.addRight (4 : ZMod 8))
    (fun k => (d (k + 4) : ℂ) * ZMod.stdAddChar (k + 4)) (fun k => (d k : ℂ) * ZMod.stdAddChar k)
    (fun _ => by simp only [Equiv.coe_addRight])
  simp only [hd, AddChar.map_add_eq_mul, h4, mul_neg, mul_one, sum_neg_distrib] at h
  linear_combination -h / 2

theorem zModEqZero_26 (d : ZMod 3 → ℤ) (hd : ∀ k, d k = d 0) :
    ∑ k, (d k : ℂ) * ZMod.stdAddChar k = 0 := by
  have h := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 3 one_ne_zero)
  simp only [AddChar.mulShift_apply, one_mul] at h
  rw [sum_congr rfl fun k _ => by rw [hd k], ← mul_sum, h, mul_zero]

theorem zModIdentity_217 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 8) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k + 4), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k + 4), f' i =
      (∑ i ∈ univ.filter (fun i => e i = k), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, zModEqUniv f e, zModEqUniv f' e', mul_sum, ← sum_sub_distrib]
  convert zModEqZero_27 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem zModIdentity_284 {ι : Type*} [Fintype ι] (f f' : ι → ℤ) (e e' : ι → ZMod 3) (m : ℤ)
    (h : ∀ k, (∑ i ∈ univ.filter (fun i => e i = k), f i) -
        m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i =
      (∑ i ∈ univ.filter (fun i => e i = 0), f i) - m * ∑ i ∈ univ.filter (fun i => e' i = 0), f' i) :
    ∑ i, (f i : ℂ) * ZMod.stdAddChar (e i) = m * ∑ i, (f' i : ℂ) * ZMod.stdAddChar (e' i) := by
  rw [← sub_eq_zero, zModEqUniv f e, zModEqUniv f' e', mul_sum, ← sum_sub_distrib]
  convert zModEqZero_26 (fun k => (∑ i ∈ univ.filter (fun i => e i = k), f i) -
    m * ∑ i ∈ univ.filter (fun i => e' i = k), f' i) h using 2 with k
  push_cast; ring

theorem sumIdentity_819 {α M : Type*} [Fintype α] [AddCommMonoid M] (F : (Fin 3 → α) → M) :
    ∑ u, F u = ∑ p : α × α × α, F ![p.1, p.2.1, p.2.2] :=
  Fintype.sum_equiv ⟨fun u => (u 0, u 1, u 2), fun p => ![p.1, p.2.1, p.2.2], fun u => finCasesExacts_4 u,
    fun _ => rfl⟩ _ _ fun u => congrArg F (finCasesExacts_4 u).symm

noncomputable def zModStdAddChar_13 (t : ZMod 3) : ℂ :=
  ∑ u : Fin 3 → ZMod 3, (stdAddCharInProof_7 u : ℂ) * ZMod.stdAddChar (t * (![2, 1, 0] ⬝ᵥ u))

theorem zModEqMul_7 (t : ZMod 3) (ht : t ≠ 0) (x : Fin 3 → ZMod 3) :
    ∑ u : Fin 3 → ZMod 3, (stdAddCharInProof_7 u : ℂ) * ZMod.stdAddChar (t * (x ⬝ᵥ u)) =
      stdAddCharInProof_7 x * zModStdAddChar_13 t := by
  have key := zModIdentity_284 (fun u : ZMod 3 × ZMod 3 × ZMod 3 => stdAddCharInProof_7 ![u.1, u.2.1, u.2.2])
    (fun u => stdAddCharInProof_7 ![u.1, u.2.1, u.2.2]) (fun u => t * (x 0 * u.1 + x 1 * u.2.1 + x 2 * u.2.2))
    (fun u => t * (2 * u.1 + 1 * u.2.1 + 0 * u.2.2)) (stdAddCharInProof_7 ![x 0, x 1, x 2])
    (univIdentity_96 t (x 0) (x 1) (x 2) ht)
  rw [finCasesExacts_4] at key
  rw [zModStdAddChar_13, sumIdentity_819, sumIdentity_819]
  convert key using 4 <;> simp [dotProduct, Fin.sum_univ_three]

noncomputable def zModStdAddChar_11 (c : Fin 6) (s : ZMod 8) : ℂ :=
  ∑ a, (logEqExp c a : ℂ) * ZMod.stdAddChar (s * zMod_75 c * a)

theorem zModEqMul_11 (c : Fin 6) (s : ZMod 8) (hs : s ^ 2 = 1) (x : ZMod 8) :
    ∑ a, (logEqExp c a : ℂ) * ZMod.stdAddChar (s * x * a) = logEqExp (stdAddCharInProof_5 c) x * zModStdAddChar_11 c s :=
  zModIdentity_217 (logEqExp c) (logEqExp c) (fun a => s * x * a) (fun a => s * zMod_75 c * a)
    (logEqExp (stdAddCharInProof_5 c) x) (univIdentity_69 c s x hs)

theorem zModIdentity_219 (s : ZMod 8) (x : Fin 3 → ZMod 8) (f : Fin 3 → ZMod 8 → ℤ) :
    ∑ w : Fin 3 → ZMod 8, (∏ i, (f i (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      ∏ i, ∑ a, (f i a : ℂ) * ZMod.stdAddChar (s * x i * a) := by
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun w _ => ?_
  simp only [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, mul_add, mul_assoc,
    AddChar.map_add_eq_mul]
  ring

theorem prodIdentity_31 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (j : Fin 6) :
    ∏ i, zModStdAddChar_11 (searchProcedure_3 n j i) s = ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s := by
  rcases hn with rfl | rfl | rfl | rfl <;> fin_cases j <;>
    simp [searchProcedure_3, Fin.prod_univ_three, mul_comm, mul_left_comm, mul_assoc]

theorem zModEqSearchProcedure {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (s : ZMod 8) (hs : s ^ 2 = 1)
    (x : Fin 3 → ZMod 8) :
    ∑ w : Fin 3 → ZMod 8, (zModZMod_4 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
      zModZMod_4 n x * (stdAddCharInProof_4 n * ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s) := by
  have hB : ∀ w : Fin 3 → ZMod 8, (zModZMod_4 n w : ℂ) =
      ∑ j, (stdAddCharInProof_3 n j : ℂ) / 2 * ∏ i, (logEqExp (searchProcedure_3 n j i) (w i) : ℂ) := by
    intro w
    have h := mulEqSearchProcedure hn (w 0) (w 1) (w 2)
    rw [finCasesExacts_4] at h
    have h' := congrArg (fun z : ℤ => (z : ℂ)) h
    push_cast at h'
    have e : ∑ j, (stdAddCharInProof_3 n j : ℂ) / 2 * ∏ i, (logEqExp (searchProcedure_3 n j i) (w i) : ℂ) =
        (∑ j, (stdAddCharInProof_3 n j : ℂ) * ∏ i, (logEqExp (searchProcedure_3 n j i) (w i) : ℂ)) / 2 := by
      rw [sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [e, ← h']
    ring
  have step : ∀ j, ∑ w : Fin 3 → ZMod 8, (∏ i, (logEqExp (searchProcedure_3 n j i) (w i) : ℂ)) *
      ZMod.stdAddChar (s * (x ⬝ᵥ w)) =
        (∏ i, (logEqExp (stdAddCharInProof_5 (searchProcedure_3 n j i)) (x i) : ℂ)) * ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s := by
    intro j
    rw [zModIdentity_219]
    simp only [zModEqMul_11 _ s hs]
    rw [prod_mul_distrib, prodIdentity_31 hn]
  have h := searchProcedureEqMul hn (x 0) (x 1) (x 2)
  rw [finCasesExacts_4] at h
  have h' := congrArg (fun z : ℤ => (z : ℂ)) h
  push_cast at h'
  calc ∑ w : Fin 3 → ZMod 8, (zModZMod_4 n w : ℂ) * ZMod.stdAddChar (s * (x ⬝ᵥ w))
      = ∑ w : Fin 3 → ZMod 8, ∑ j, (stdAddCharInProof_3 n j : ℂ) / 2 *
          ((∏ i, (logEqExp (searchProcedure_3 n j i) (w i) : ℂ)) * ZMod.stdAddChar (s * (x ⬝ᵥ w))) := by
        refine sum_congr rfl fun w _ => ?_
        rw [hB w, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, (stdAddCharInProof_3 n j : ℂ) / 2 * ((∏ i, (logEqExp (stdAddCharInProof_5 (searchProcedure_3 n j i)) (x i) : ℂ)) *
          ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => by rw [← mul_sum, step]
    _ = (∑ j, (stdAddCharInProof_3 n j : ℂ) * ∏ i, (logEqExp (stdAddCharInProof_5 (searchProcedure_3 n j i)) (x i) : ℂ)) *
          (∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s) / 2 := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun j _ => by ring
    _ = zModZMod_4 n x * (stdAddCharInProof_4 n * ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) s) := by
        rw [h']
        ring

theorem expEqZMod_2 (t D : ℤ) :
    Complex.exp (-2 * π * I * t * D / 24) =
      ZMod.stdAddChar ((t * D : ℤ) : ZMod 3) * ZMod.stdAddChar ((-3 * t * D : ℤ) : ZMod 8) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_intCast, ZMod.toCircle_intCast,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

def residueFieldValuationSubring (y : Fin 3 → Fin 24) : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) :=
  (fun i => ((y i : ℕ) : ZMod 3), fun i => ((y i : ℕ) : ZMod 8))

theorem bijectiveInProof_27 : Function.Bijective residueFieldValuationSubring := by
  refine (Fintype.bijective_iff_injective_and_card residueFieldValuationSubring).2 ⟨fun y y' h => funext fun i => ?_, ?_⟩
  · exact aEqB_138 (y i) (y' i) (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i)
  · simp [ZMod.card]

theorem zModIdentity_326 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) (t : ℤ) (ht : IsCoprime t 6) :
    ∃ c : ℂ, ∀ x : Fin 3 → ℤ, ∑ y : Fin 3 → Fin 24, (zMod_205 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * zMod_205 n x := by
  have h3 : (t : ZMod 3) ≠ 0 := fun h => by
    have := ht.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd t 3).1 h) (by norm_num)
    norm_num [Int.isUnit_iff] at this
  have h8Impl : ((-3 * t : ℤ) : ZMod 8) ^ 2 = 1 := by
    have h2 : ¬ (2 : ℤ) ∣ t := fun h => by
      have := ht.isUnit_of_dvd' h (by norm_num)
      norm_num [Int.isUnit_iff] at this
    have hr : (-3 * t) % 8 = 1 ∨ (-3 * t) % 8 = 3 ∨ (-3 * t) % 8 = 5 ∨ (-3 * t) % 8 = 7 := by omega
    have e := ZMod.intCast_mod (-3 * t) 8
    rw [Nat.cast_ofNat] at e
    rw [← e]
    rcases hr with h | h | h | h <;> rw [h] <;> decide
  refine ⟨zModStdAddChar_13 t * (stdAddCharInProof_4 n * ∏ i, zModStdAddChar_11 (searchProcedure_3 n 0 i) ((-3 * t : ℤ) : ZMod 8)),
    fun x => ?_⟩
  have hsplit : ∀ y : Fin 3 → Fin 24, (zMod_205 n fun i => ((y i : ℕ) : ℤ) : ℂ) *
      Complex.exp (-2 * π * I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) =
        ((stdAddCharInProof_7 (residueFieldValuationSubring y).1 : ℂ) *
          ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ (residueFieldValuationSubring y).1))) *
        ((zModZMod_4 n (residueFieldValuationSubring y).2 : ℂ) *
          ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ (residueFieldValuationSubring y).2))) := by
    intro y
    rw [expEqZMod_2]
    simp only [zMod_205, residueFieldValuationSubring, dotProduct, Int.cast_natCast]
    push_cast
    ring
  have hsum := bijectiveInProof_27.sum_comp (fun p : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 8) =>
    ((stdAddCharInProof_7 p.1 : ℂ) * ZMod.stdAddChar ((t : ZMod 3) * ((fun i => (x i : ZMod 3)) ⬝ᵥ p.1))) *
    ((zModZMod_4 n p.2 : ℂ) *
      ZMod.stdAddChar (((-3 * t : ℤ) : ZMod 8) * ((fun i => (x i : ZMod 8)) ⬝ᵥ p.2))))
  rw [sum_congr rfl fun y _ => hsplit y, hsum, Fintype.sum_prod_type]
  dsimp only
  rw [← sum_mul_sum, zModEqMul_7 _ h3, zModEqSearchProcedure hn _ h8Impl]
  simp only [zMod_205]
  push_cast
  ring

end CorollariesCondition_12

open CorollariesCondition_12 in
theorem zMod_82 : CorollariesCondition_12 := fun _ hn =>
  ⟨zMod_205 _, zModEqZMOD hn, zModIdentity_292 _, zModIdentity_326 hn⟩

end Corollaries
