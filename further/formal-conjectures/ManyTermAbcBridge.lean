import Mathlib

/-!
# Bridge: the further theorem `ManyTermAbc.Statement` implies the Formal Conjectures abc statements

* `FC.ABC`: copies of `ABC.radical`, `ABC.quality` and of the statements of `ABC.abc`,
  `ABC.abc.variants.lt_constant_mul`, `ABC.abc.variants.quality` from
  FormalConjectures/Wikipedia/ABC.lean (google-deepmind/formal-conjectures, commit dafc97c4;
  each sorry'd theorem turned into a `def … : Prop`; block identical to the one in ABCBridge.lean).
* `ManyTermAbc`: copy of further/statements/ManyTermAbc.lean.

The many-term abc inequality is used only for `n = 2` (three terms, so `C(2, 2) = 1`), the field `K = ℚ`
(degree 1, discriminant 1) and the tuple `x = (a, b, -c)`.  For coprime `a + b = c`:
* `affineHeight x = log c` (the infinite place of `ℚ` gives `max(a, b, c) = c`; at each finite place the
  sup of `|a|_v, |b|_v, |c|_v` is 1 because `a, b` are coprime);
* `logRadical x ≤ log rad(abc)` (a finite place `v` counted in `logRadical` contains `abc`, hence
  `rad(abc)`, and then `log N(v) ≤ -log |rad(abc)|_v`; the product formula gives
  `Σ_v -log |rad(abc)|_v = log rad(abc)`).
Hence `log c ≤ (1 + 1/(t + 1)) log rad(abc) + A(2, 1, t)`, i.e. `c ≤ e^A rad(abc)^(1 + 1/(t + 1))`.
The FC derivations of `abc_statement` and `quality_statement` from `lt_constant_mul_statement` are those of
ABCBridge.lean.
-/

namespace FC.ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

/--
For every positive real number `ε`, there exist only finitely many triples `(a, b, c)` of coprime positive integers, with `a + b = c`, such that `c > rad(abc)^(1+ε)`
-/
def abc_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ (radical <| a * b * c : ℝ)^(1 + ε) < c}.Finite

/--
For every positive real number ε, there exists a constant `K_ε` such that for all triples (a, b, c) of coprime positive integers, with a + b = c we have `c < K_ε rad(abc)^(1+ε)`.
-/
def lt_constant_mul_statement : Prop := ∀ ε : ℝ, 0 < ε → ∃ K,
    ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    c < K * (radical <| a * b * c : ℝ)^(1 + ε)

/--
For every positive real number ε, there exist only finitely many triples `(a, b, c)` of coprime positive integers with `a + b = c` such that `q(a, b, c) > 1 + ε`.
-/
def quality_statement : Prop := ∀ ε : ℝ, 0 < ε →
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧ ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
    a + b = c ∧ quality a b c > (1 + ε)}.Finite

end FC.ABC

section StatementCopy

-- Copy of further/statements/ManyTermAbc.lean of the repository (sha256 736e5b6ec1c80b0e0d2cfea6acdd35d0335e06d4d334ef11245131b0c85d8463), without its import line.
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/-! Many-term abc over number fields with a computable constant: there is a computable A : ℕ × ℕ × ℕ → ℕ such that for
n ≥ 2, every t, every number field K of degree d and every x ∈ K^(n+1) with Σ xᵢ = 0 and no vanishing proper subsum,
affineHeight x ≤ (C(n, 2) + 1/(t + 1)) · logRadical x + A(n, d, t) · (1 + log |disc K|). No exceptional set; here
`affineHeight x` is the absolute logarithmic projective height of the whole tuple.
Proved in the source as `ExplicitBounds.SubspaceTheorem.manyTermAbc_computable` (project 11). -/

namespace ManyTermAbc

section

noncomputable section
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def infiniteNorm (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def finiteNorm (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def relativeLogHeight (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, infiniteNorm w x ^ w.mult) * ∏ᶠ v : FinitePlace K, finiteNorm v x

def affineHeight (x : Fin n → K) : ℝ := Real.log (relativeLogHeight x) / (Module.finrank ℚ K : ℝ)

def logRadical (x : Fin (n + 1) → K) : ℝ :=
  (∑ᶠ v : FinitePlace K, if ∃ i j, v (x i) ≠ v (x j) then
      Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0) / (Module.finrank ℚ K : ℝ)

def NoVanishingSubsum (x : Fin (n + 1) → K) : Prop :=
  ∀ I : Finset (Fin (n + 1)), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, x i ≠ 0

def ManyTermAbcBound (n d t A : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 → NoVanishingSubsum x →
      affineHeight x ≤ ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) * logRadical x + A * (1 + Real.log |(discr K : ℝ)|)

def ManyTermAbcWith (A : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ n d t : ℕ, 2 ≤ n → ManyTermAbcBound n d t (A n d t)
def ManyTermAbcComputable : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ManyTermAbcWith fun n d t => A (n, d, t)

end

end

def Statement : Prop := ManyTermAbcComputable

end ManyTermAbc

end StatementCopy

namespace ManyTermAbcBridge

open NumberField ManyTermAbc

/-! ### Finite places of `ℚ` -/

section Places

variable (v : FinitePlace ℚ)

theorem val_natCast_eq (n : ℕ) :
    v (n : ℚ) = ‖FinitePlace.embedding v.maximalIdeal (algebraMap (𝓞 ℚ) ℚ (n : 𝓞 ℚ))‖ := by
  rw [FinitePlace.norm_embedding_eq, map_natCast (algebraMap (𝓞 ℚ) ℚ)]

theorem val_natCast_le_one (n : ℕ) : v (n : ℚ) ≤ 1 := by
  rw [val_natCast_eq]
  exact FinitePlace.norm_le_one ℚ v.maximalIdeal (n : 𝓞 ℚ)

theorem val_natCast_eq_one_iff (n : ℕ) :
    v (n : ℚ) = 1 ↔ (n : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
  rw [val_natCast_eq]
  exact FinitePlace.norm_eq_one_iff_notMem ℚ v.maximalIdeal (n : 𝓞 ℚ)

/-- Coprime naturals do not both lie in a maximal ideal of `𝓞 ℚ`. -/
theorem not_both_mem {a b : ℕ} (h : a.Coprime b) :
    (a : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal ∨ (b : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
  by_contra hc
  push Not at hc
  obtain ⟨ha, hb⟩ := hc
  have hg : ((Nat.gcd a b : ℕ) : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one] at hg
  have h1 : ((1 : ℤ) : 𝓞 ℚ) =
      (a : 𝓞 ℚ) * (Nat.gcdA a b : 𝓞 ℚ) + (b : 𝓞 ℚ) * (Nat.gcdB a b : 𝓞 ℚ) := by
    have := congrArg (fun z : ℤ => (z : 𝓞 ℚ)) hg
    push_cast at this ⊢
    exact this
  have : (1 : 𝓞 ℚ) ∈ v.maximalIdeal.asIdeal := by
    rw [← Int.cast_one, h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_right _ _ hb)
  exact v.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- If a maximal ideal of `𝓞 ℚ` contains `n ≠ 0`, it contains the radical of `n`. -/
theorem radical_mem {n : ℕ} (hn : n ≠ 0) (h : (n : 𝓞 ℚ) ∈ v.maximalIdeal.asIdeal) :
    ((FC.ABC.radical n : ℕ) : 𝓞 ℚ) ∈ v.maximalIdeal.asIdeal := by
  have hP := v.maximalIdeal.isPrime
  have hn' : (n : 𝓞 ℚ) = ∏ p ∈ n.primeFactors, (p : 𝓞 ℚ) ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  rw [hn', Ideal.IsPrime.prod_mem_iff] at h
  obtain ⟨p, hp, hpP⟩ := h
  have hpP' : (p : 𝓞 ℚ) ∈ v.maximalIdeal.asIdeal := hP.mem_of_pow_mem _ hpP
  refine Ideal.mem_of_dvd _ ?_ hpP'
  exact Nat.cast_dvd_cast (Finset.dvd_prod_of_mem id hp)

/-- At a finite place containing the nonzero integer `r`, `log N(v) ≤ -log |r|_v`. -/
theorem log_absNorm_le {r : 𝓞 ℚ} (hr : r ≠ 0) (hmem : r ∈ v.maximalIdeal.asIdeal) :
    Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤ -Real.log (v (r : ℚ)) := by
  have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hr
  set N : ℝ := (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) with hN
  set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {r})
  have hspan : Ideal.span {r} ≠ 0 := by simpa using hr
  have hfin : FiniteMultiplicity v.maximalIdeal.asIdeal (Ideal.span {r}) :=
    FiniteMultiplicity.of_prime_left v.maximalIdeal.prime hspan
  have hm : 0 < m := multiplicity_pos_of_dvd (Ideal.dvd_span_singleton.2 hmem) hfin
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    rw [hN]; exact_mod_cast this
  have hNm : N ≤ N ^ m := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ m := pow_le_pow_right₀ hN1.le hm
  have hv : v (r : ℚ) = (N ^ m)⁻¹ := eq_inv_of_mul_eq_one_left (by exact_mod_cast key)
  rw [hv, Real.log_inv, neg_neg]
  exact Real.log_le_log (by linarith) hNm

end Places

/-- A sum of `log N(v)` over finite places of `ℚ` containing the integer `r ≠ 0` is at most `log r`
(product formula). -/
theorem finsum_le_log {r : ℕ} (hr : r ≠ 0) (P : FinitePlace ℚ → Prop) [DecidablePred P]
    (hP : ∀ v, P v → ((r : 𝓞 ℚ)) ∈ v.maximalIdeal.asIdeal) :
    (∑ᶠ v : FinitePlace ℚ, if P v then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0)
      ≤ Real.log r := by
  have hr' : (r : 𝓞 ℚ) ≠ 0 := by exact_mod_cast hr
  have hrq : ((r : 𝓞 ℚ) : ℚ) = (r : ℚ) := by simp
  have hrq0 : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  set f : FinitePlace ℚ → ℝ := fun v =>
    if P v then Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) else 0 with hf
  set g : FinitePlace ℚ → ℝ := fun v => -Real.log (v (r : ℚ)) with hg
  have hpos : ∀ v : FinitePlace ℚ, 0 < v (r : ℚ) := fun v => FinitePlace.pos_iff.2 hrq0
  have hg0 : ∀ v, 0 ≤ g v := fun v => by
    simp only [hg, neg_nonneg]; exact Real.log_nonpos (hpos v).le (val_natCast_le_one v r)
  have hfg : f ≤ g := by
    intro v
    simp only [hf]
    split_ifs with h
    · have := log_absNorm_le v hr' (hP v h)
      rw [hrq] at this
      exact this
    · exact hg0 v
  have hf0 : ∀ v, 0 ≤ f v := fun v => by
    simp only [hf]
    split_ifs
    · exact Real.log_nonneg
        (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le)
    · exact le_refl 0
  have hgfin : Function.HasFiniteSupport g := by
    have hm := FinitePlace.hasFiniteMulSupport hrq0
    refine Set.Finite.subset hm ?_
    intro v hv
    simp only [Function.mem_support, hg, ne_eq, neg_eq_zero] at hv
    simp only [Function.mem_mulSupport]
    intro h1
    exact hv (by rw [h1, Real.log_one])
  have hffin : Function.HasFiniteSupport f := by
    refine Set.Finite.subset hgfin ?_
    intro v hv
    simp only [Function.mem_support] at hv ⊢
    intro h0
    exact hv (le_antisymm (h0 ▸ hfg v) (hf0 v))
  calc ∑ᶠ v, f v ≤ ∑ᶠ v, g v := finsum_le_finsum hffin hgfin hfg
    _ = Real.log r := by
      simp only [hg]
      rw [finsum_neg_distrib, ← Real.log_finprod hpos, FinitePlace.prod_eq_inv_abs_norm hrq0]
      simp

/-! ### The tuple `(a, b, -c)` -/

section Triple

variable {a b c : ℕ}

/-- The tuple `x = (a, b, -c) ∈ ℚ³`. -/
def triple (a b c : ℕ) : Fin 3 → ℚ := ![(a : ℚ), (b : ℚ), -(c : ℚ)]

theorem triple_sum (habc : a + b = c) : ∑ i, triple a b c i = 0 := by
  simp only [triple, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← habc]; push_cast; ring

theorem triple_noVanishing (ha : 0 < a) (hb : 0 < b) (habc : a + b = c) :
    NoVanishingSubsum (triple a b c) := by
  intro I hne hU
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hc' : (c : ℚ) = a + b := by rw [← habc]; push_cast; ring
  have hc0 : (c : ℚ) ≠ 0 := by rw [hc']; positivity
  fin_cases I <;> simp_all [triple] <;> first | (intro h; apply hc0; linarith) | exact hU rfl

theorem infiniteNorm_triple (w : InfinitePlace ℚ) (habc : a + b = c) :
    infiniteNorm w (triple a b c) = c := by
  unfold infiniteNorm
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> simp [triple] <;> omega
  · refine le_ciSup_of_le (Set.finite_range _).bddAbove 2 ?_
    simp [triple]

theorem finiteNorm_triple (v : FinitePlace ℚ) (hcop : a.Coprime b) :
    finiteNorm v (triple a b c) = 1 := by
  unfold finiteNorm
  apply le_antisymm
  · apply ciSup_le
    intro i
    fin_cases i <;> simp [triple, val_natCast_le_one]
  · rcases not_both_mem v hcop with h | h
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove 0 ?_
      simp [triple, (val_natCast_eq_one_iff v a).2 h]
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove 1 ?_
      simp [triple, (val_natCast_eq_one_iff v b).2 h]

theorem mult_eq_one (w : InfinitePlace ℚ) : w.mult = 1 := by
  exact InfinitePlace.mult_isReal ⟨w, Subsingleton.elim Rat.infinitePlace w ▸ Rat.isReal_infinitePlace⟩

theorem affineHeight_triple (hcop : a.Coprime b) (habc : a + b = c) :
    affineHeight (triple a b c) = Real.log c := by
  unfold affineHeight relativeLogHeight
  simp only [infiniteNorm_triple _ habc, finiteNorm_triple _ hcop, finprod_one, mul_one,
    mult_eq_one, pow_one, Module.finrank_self, Nat.cast_one, div_one]
  simp

theorem radical_pos (n : ℕ) : 0 < FC.ABC.radical n :=
  Finset.prod_pos fun _ hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

theorem logRadical_triple_le (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logRadical (triple a b c) ≤ Real.log (FC.ABC.radical (a * b * c)) := by
  unfold logRadical
  rw [Module.finrank_self, Nat.cast_one, div_one]
  apply finsum_le_log (radical_pos _).ne' (fun v => ∃ i j, v (triple a b c i) ≠ v (triple a b c j))
  rintro v ⟨i, j, hij⟩
  apply radical_mem v (by positivity)
  by_contra hnot
  push_cast at hnot
  have hA : (a : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := fun h =>
    hnot (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hB : (b : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := fun h =>
    hnot (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hC : (c : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := fun h => hnot (Ideal.mul_mem_left _ _ h)
  have hall : ∀ k, v (triple a b c k) = 1 := by
    intro k
    fin_cases k <;> simp [triple, (val_natCast_eq_one_iff v _).2 hA,
      (val_natCast_eq_one_iff v _).2 hB, (val_natCast_eq_one_iff v _).2 hC]
  exact hij (by rw [hall i, hall j])

/-- The case `n = 2`, `K = ℚ`, `x = (a, b, -c)` of the many-term abc bound. -/
theorem log_le_of_bound {A t : ℕ} (hbound : ManyTermAbcBound 2 1 t A) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hcop : a.Coprime b) (habc : a + b = c) :
    Real.log c ≤ (1 + 1 / ((t : ℝ) + 1)) * Real.log (FC.ABC.radical (a * b * c)) + A := by
  have h := hbound ℚ (Module.finrank_self ℚ) (triple a b c) (triple_sum habc)
    (triple_noVanishing ha hb habc)
  rw [affineHeight_triple hcop habc, Rat.numberField_discr] at h
  have hlr := logRadical_triple_le ha hb hc
  have hco : (0 : ℝ) ≤ 1 + 1 / ((t : ℝ) + 1) := by positivity
  have h2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  rw [h2] at h
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at h
  linarith [mul_le_mul_of_nonneg_left hlr hco]

end Triple

/-! ### The Formal Conjectures statements -/

/-- Pairwise coprimality of `{a, b, c}` with `a + b = c`, `0 < a` gives `a.Coprime b`
(also when `a = b`, where the set collapses to `{a, 2a}` and coprimality forces `a = 1`).
(Copied from ABCBridge.lean.) -/
theorem coprime_of_pairwise {a b c : ℕ} (ha : 0 < a)
    (hp : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime) (habc : a + b = c) : a.Coprime b := by
  by_cases hab : a = b
  · subst hab
    have hac : a ≠ c := by omega
    have h1 : a.Coprime c := hp (by simp) (by simp) hac
    have h2 : a = 1 := Nat.Coprime.eq_one_of_dvd h1 ⟨2, by omega⟩
    rw [h2]
    exact Nat.coprime_one_left _
  · exact hp (by simp) (by simp) hab

theorem one_le_radical (n : ℕ) : (1 : ℝ) ≤ (FC.ABC.radical n : ℝ) := by
  exact_mod_cast radical_pos n

/-- A. The many-term abc statement implies `ABC.abc.variants.lt_constant_mul`. -/
theorem fc_lt_constant_mul_of_alpoge (h : ManyTermAbc.Statement) :
    FC.ABC.lt_constant_mul_statement := by
  obtain ⟨A, -, hA⟩ := h
  intro ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨Real.exp (A (2, 1, t)) + 1, ?_⟩
  intro a b c ha hb hc hp habc
  have hcop := coprime_of_pairwise ha hp habc
  have hlog := log_le_of_bound (A := A (2, 1, t)) (hA 2 1 t le_rfl) ha hb hc hcop habc
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  generalize ((A (2, 1, t) : ℕ) : ℝ) = T at *
  have hr0 : 0 < r := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 : (c : ℝ) ≤ Real.exp T * r ^ (1 + 1 / ((t : ℝ) + 1)) := by
    rw [Real.rpow_def_of_pos hr0, ← Real.exp_add]
    calc (c : ℝ) = Real.exp (Real.log c) := (Real.exp_log hc0).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hpos : 0 < r ^ (1 + ε) := Real.rpow_pos_of_pos hr0 _
  have hle : r ^ (1 + 1 / ((t : ℝ) + 1)) ≤ r ^ (1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  calc (c : ℝ) ≤ Real.exp T * r ^ (1 + 1 / ((t : ℝ) + 1)) := h1
    _ ≤ Real.exp T * r ^ (1 + ε) := mul_le_mul_of_nonneg_left hle (Real.exp_pos T).le
    _ < (Real.exp T + 1) * r ^ (1 + ε) := by linarith

/-- B. The many-term abc statement implies `ABC.abc` (finiteness).
(Same derivation as in ABCBridge.lean.) -/
theorem fc_abc_of_alpoge (h : ManyTermAbc.Statement) : FC.ABC.abc_statement := by
  intro ε hε
  obtain ⟨K, hK⟩ := fc_lt_constant_mul_of_alpoge h (ε / 2) (by positivity)
  refine ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
    ((Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊).prod
      (Set.finite_Iio ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊))).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hlt⟩
  have h2 := hK a b c ha hb hc hp habc
  have hr := one_le_radical (a * b * c)
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hsplit : r ^ (1 + ε) = r ^ (1 + ε / 2) * r ^ (ε / 2) := by
    rw [← Real.rpow_add hr0]; ring_nf
  have hx : 0 < r ^ (1 + ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hy : 0 < r ^ (ε / 2) := Real.rpow_pos_of_pos hr0 _
  have hKy : r ^ (ε / 2) < K := by
    have : r ^ (1 + ε / 2) * r ^ (ε / 2) < r ^ (1 + ε / 2) * K := by
      rw [← hsplit, mul_comm _ K]; linarith
    exact lt_of_mul_lt_mul_left this hx.le
  have hK0 : 0 < K := by linarith
  have hrK : r ≤ K ^ (2 / ε) := by
    have h3 : (r ^ (ε / 2)) ^ (2 / ε) ≤ K ^ (2 / ε) :=
      Real.rpow_le_rpow hy.le hKy.le (by positivity)
    rwa [← Real.rpow_mul hr0.le, show ε / 2 * (2 / ε) = 1 by field_simp, Real.rpow_one] at h3
  have hcB : (c : ℝ) < K * (K ^ (2 / ε)) ^ (1 + ε / 2) := by
    have : r ^ (1 + ε / 2) ≤ (K ^ (2 / ε)) ^ (1 + ε / 2) :=
      Real.rpow_le_rpow hr0.le hrK (by positivity)
    calc (c : ℝ) < K * r ^ (1 + ε / 2) := h2
      _ ≤ K * (K ^ (2 / ε)) ^ (1 + ε / 2) := mul_le_mul_of_nonneg_left this hK0.le
  have hcN : c < ⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ := by
    have : (c : ℝ) < (⌈K * (K ^ (2 / ε)) ^ (1 + ε / 2)⌉₊ : ℝ) :=
      lt_of_lt_of_le hcB (Nat.le_ceil _)
    exact_mod_cast this
  simp only [Set.mem_prod, Set.mem_Iio]
  omega

/-- C. The many-term abc statement implies `ABC.abc.variants.quality`.
(Same derivation as in ABCBridge.lean.) -/
theorem fc_quality_of_alpoge (h : ManyTermAbc.Statement) :
    FC.ABC.quality_statement := by
  intro ε hε
  refine (fc_abc_of_alpoge h ε hε).subset ?_
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hp, habc, hq⟩
  refine ⟨ha, hb, hc, hp, habc, ?_⟩
  have hr := one_le_radical (a * b * c)
  unfold FC.ABC.quality at hq
  generalize (FC.ABC.radical (a * b * c) : ℝ) = r at *
  have hr0 : 0 < r := by linarith
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rcases (Real.log_nonneg hr).eq_or_lt with h0 | h0
  · rw [← h0, div_zero] at hq
    linarith
  · have h1 : (1 + ε) * Real.log r < Real.log c := (lt_div_iff₀ h0).mp hq
    calc r ^ (1 + ε) = Real.exp (Real.log r * (1 + ε)) := Real.rpow_def_of_pos hr0 _
      _ < Real.exp (Real.log c) := Real.exp_lt_exp.mpr (by linarith)
      _ = c := Real.exp_log hc0

end ManyTermAbcBridge

#print FC.ABC.lt_constant_mul_statement
#print axioms ManyTermAbcBridge.fc_lt_constant_mul_of_alpoge
#print axioms ManyTermAbcBridge.fc_abc_of_alpoge
#print axioms ManyTermAbcBridge.fc_quality_of_alpoge
