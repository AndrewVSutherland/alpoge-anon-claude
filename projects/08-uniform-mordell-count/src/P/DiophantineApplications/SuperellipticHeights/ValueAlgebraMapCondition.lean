module
public import P.DiophantineApplications.SuperellipticHeights.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves.NumberFieldFactorialCondition
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement Corollaries.ModelValuationSubringFieldAdjoinData Finset

section Bounds
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ)

theorem mulLeMulCastNonneg {N N' : ℕ} {x : F} {B B' : ℝ} (h : IsNonarchimedeanCondition w N x B) (hN : N ≤ N')
    (hB : B ≤ B') (h0 : 0 ≤ B) : IsNonarchimedeanCondition w N' x B' :=
  ⟨h.1.trans (mul_le_mul (by exact_mod_cast hN) hB h0 (Nat.cast_nonneg _)),
    fun hw => (h.2 hw).trans hB⟩

theorem corollariesCurves_21 {x : F} {B : ℝ} (h : w x ≤ B) : IsNonarchimedeanCondition w 1 x B :=
  ⟨by simpa using h, fun _ => h⟩

theorem zeroLeOne_2 {N : ℕ} {x : F} {B : ℝ} (h : w x ≤ 1) (hN : 1 ≤ N) (hB : 1 ≤ B) :
    IsNonarchimedeanCondition w N x B :=
  mulLeMulCastNonneg w (corollariesCurves_21 w h) hN hB zero_le_one

theorem mapMulMulLeMul {N N' : ℕ} {x y : F} {B B' : ℝ} (hx : IsNonarchimedeanCondition w N x B)
    (hy : IsNonarchimedeanCondition w N' y B') : IsNonarchimedeanCondition w (N * N') (x * y) (B * B') := by
  refine ⟨?_, fun hw => ?_⟩
  · rw [map_mul]
    calc w x * w y ≤ (N * B) * (N' * B') :=
          mul_le_mul hx.1 hy.1 (w.nonneg _) ((w.nonneg _).trans hx.1)
      _ = ((N * N' : ℕ) : ℝ) * (B * B') := by push_cast; ring
  · rw [map_mul]
    exact mul_le_mul (hx.2 hw) (hy.2 hw) (w.nonneg _) ((w.nonneg _).trans (hx.2 hw))

theorem cardMembership_37 {ι : Type} (s : Finset ι) {N : ℕ} (x : ι → F) {B : ℝ} (h0 : 0 ≤ B)
    (h : ∀ i ∈ s, IsNonarchimedeanCondition w N (x i) B) : IsNonarchimedeanCondition w (s.card * N) (∑ i ∈ s, x i) B := by
  refine ⟨?_, fun hw => ?_⟩
  · calc w (∑ i ∈ s, x i) ≤ ∑ i ∈ s, w (x i) := AbsoluteValue.sum_le w s x
      _ ≤ ∑ _i ∈ s, (N * B : ℝ) := Finset.sum_le_sum fun i hi => (h i hi).1
      _ = ((s.card * N : ℕ) : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hw _ _).trans (sup_le ((h a (mem_insert_self a s)).2 hw)
        (ih fun i hi => h i (mem_insert_of_mem hi)))

theorem posMapMul {N : ℕ} {x ρ : F} {B B' : ℝ} (hρ : ρ ≠ 0) (h : IsNonarchimedeanCondition w N (ρ * x) B')
    (hB : B' = w ρ * B) : IsNonarchimedeanCondition w N x B := by
  have hp : 0 < w ρ := w.pos hρ
  subst hB
  obtain ⟨h1, h2⟩ := h
  rw [map_mul] at h1 h2
  refine ⟨?_, fun hw => ?_⟩
  · rw [mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 hp
  · exact le_of_mul_le_mul_left (h2 hw) hp

theorem evalInProof_30 (p : F[X]) {n : ℕ} {z : F} {ν : ℝ} (hn : p.natDegree ≤ n)
    (hp : ∀ j, w (p.coeff j) ≤ ν) (hz : w z ≤ 1) (hν : 0 ≤ ν) : IsNonarchimedeanCondition w (n + 1) (p.eval z) ν := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  have := cardMembership_37 w (Finset.range (n + 1)) (fun i => p.coeff i * z ^ i) hν fun i _ =>
    corollariesCurves_21 w (by
      rw [map_mul, map_pow]
      calc w (p.coeff i) * w z ^ i ≤ ν * 1 :=
            mul_le_mul (hp i) (pow_le_one₀ (w.nonneg _) hz) (by positivity) hν
        _ = ν := mul_one ν)
  simpa using this

theorem mapMulDivMulCancel {N N₂ : ℕ} {x d u : F} {B B₂ : ℝ} (h : IsNonarchimedeanCondition w N x (B * w d))
    (hu : IsNonarchimedeanCondition w N₂ u B₂) (hu0 : u ≠ 0) (hB : 0 ≤ B) :
    IsNonarchimedeanCondition w (N * N₂) x (B * B₂ * w (d / u)) := by
  have hd : w d = w (d / u) * w u := by rw [← map_mul, div_mul_cancel₀ d hu0]
  rw [hd] at h
  refine ⟨?_, fun hw => ?_⟩
  · calc w x ≤ N * (B * (w (d / u) * w u)) := h.1
      _ ≤ N * (B * (w (d / u) * (N₂ * B₂))) := by gcongr; exact hu.1
      _ = ((N * N₂ : ℕ) : ℝ) * (B * B₂ * w (d / u)) := by push_cast; ring
  · calc w x ≤ B * (w (d / u) * w u) := h.2 hw
      _ ≤ B * (w (d / u) * B₂) := by gcongr; exact hu.2 hw
      _ = B * B₂ * w (d / u) := by ring

theorem addEqOne_29 {x : F} (hw : IsNonarchimedean w) (hx : w x < 1) : w (x + 1) = 1 := by
  apply le_antisymm
  · exact (hw x 1).trans (sup_le hx.le (by simp))
  · by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 : w ((x + 1) + -x) ≤ w (x + 1) ⊔ w (-x) := hw _ _
    rw [map_neg_eq_map, add_neg_cancel_comm, map_one] at h1
    exact absurd h1 (not_le.2 (sup_lt_iff.2 ⟨hlt, hx⟩))

theorem cardEval {m n G₃ : ℕ} {ι : Type} [Fintype ι] {z : F} {ν M : ℝ}
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → F) (v : ι → F) (hz : w z ≤ 1) (hν : 1 ≤ ν)
    (hc : ∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν)
    (he : ∀ l, IsNonarchimedeanCondition w G₃ (e l) (ν ^ G₃)) (hvImpl : ∀ i, w (v i) ≤ M) (hM : 0 ≤ M) :
    IsNonarchimedeanCondition w ((m + 1) * (Fintype.card ι * ((n + 1) * G₃ * 1))) (∑ l, ∑ i, (c l i).eval z * e l * v i)
      (ν * ν ^ G₃ * M) := by
  have realInProof_32 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ ν * ν ^ G₃ * M := by positivity
  have := cardMembership_37 w univ _ hB fun l _ => cardMembership_37 w univ _ hB fun i _ =>
    mapMulMulLeMul w (mapMulMulLeMul w (evalInProof_30 w (c l i) (hc l i).1 (hc l i).2 hz realInProof_32) (he l))
      (corollariesCurves_21 w (hvImpl i))
  simpa using this
end Bounds

section Values
variable {F K : Type} [Field F] [Field K] [Algebra F K]

def ValueAlgebraMapCondition (O : pointsImpl F K) : Prop := ∃ φ : O.1 →+* F, (∀ f : O.1, φ f = valueImpl O f) ∧
  (∀ c : F, valueImpl O (algebraMap F K c) = c) ∧ ∀ f, valueImpl O f ≠ 0 → f⁻¹ ∈ O.1

variable {O : pointsImpl F K}

theorem valueIdentity_2 (hO : ValueAlgebraMapCondition O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f + g) = valueImpl O f + valueImpl O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_add φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem mulDistinct (hO : ValueAlgebraMapCondition O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1) :
    valueImpl O (f * g) = valueImpl O f * valueImpl O g := by
  obtain ⟨φ, hφ, -⟩ := hO
  have := map_mul φ ⟨f, hf⟩ ⟨g, hg⟩
  rw [hφ, hφ, hφ] at this
  exact this

theorem valueEqEval (hO : ValueAlgebraMapCondition O) (c : F) : valueImpl O (algebraMap F K c) = c := by
  obtain ⟨-, -, h, -⟩ := hO
  exact h c

theorem iffValuationMapSubLt (hO : ValueAlgebraMapCondition O) : valueImpl O 0 = 0 := by
  simpa using valueEqEval hO 0

theorem valueEqOne (hO : ValueAlgebraMapCondition O) : valueImpl O 1 = 1 := by
  simpa using valueEqEval hO 1

theorem valueIdentity_5 (hO : ValueAlgebraMapCondition O) {f : K} (hf : f ∈ O.1) (n : ℕ) :
    valueImpl O (f ^ n) = valueImpl O f ^ n := by
  induction n with
  | zero => simpa using valueEqOne hO
  | succ n ih => rw [pow_succ, mulDistinct hO (pow_mem hf n) hf, ih, pow_succ]

theorem valueIdentity_4 (hO : ValueAlgebraMapCondition O) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ valueImpl O (∑ i ∈ s, f i) = ∑ i ∈ s, valueImpl O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using iffValuationMapSubLt hO
  | insert a s ha ih =>
    have ih' := ih fun i hi => hf i (mem_insert_of_mem hi)
    have hfaImpl := hf a (mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem hfaImpl ih'.1, by rw [valueIdentity_2 hO hfaImpl ih'.1, ih'.2]⟩

theorem valueIdentity_6 (hO : ValueAlgebraMapCondition O) {f : K} (hf : f ∈ O.1) (h : valueImpl O f ≠ 0) :
    f⁻¹ ∈ O.1 ∧ valueImpl O f⁻¹ = (valueImpl O f)⁻¹ := by
  have hi : f⁻¹ ∈ O.1 := by
    obtain ⟨-, -, -, h'⟩ := hO
    exact h' f h
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact h (iffValuationMapSubLt hO)
  refine ⟨hi, ?_⟩
  have := mulDistinct hO hf hi
  rw [mul_inv_cancel₀ rEqZero, valueEqOne hO] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem valueEqAeval_3 (hO : ValueAlgebraMapCondition O) {f g : K} (hf : f ∈ O.1) (hg : g ∈ O.1)
    (h : valueImpl O g ≠ 0) : valueImpl O (f / g) = valueImpl O f / valueImpl O g := by
  obtain ⟨hi, hvImpl⟩ := valueIdentity_6 hO hg h
  rw [div_eq_mul_inv, mulDistinct hO hf hi, hvImpl, div_eq_mul_inv]

theorem regAtEqMvPolynomial (hO : ValueAlgebraMapCondition O) {x : K} (hx : x ∈ O.1) (p : F[X]) :
    aeval x p ∈ O.1 ∧ valueImpl O (aeval x p) = p.eval (valueImpl O x) := by
  refine Polynomial.induction_on p (fun a => ?_) (fun p q hp hq => ?_) (fun n a h => ?_)
  · simpa using And.intro (O.2.1 a) (valueEqEval hO a)
  · rw [map_add, eval_add]
    exact ⟨add_mem hp.1 hq.1, by rw [valueIdentity_2 hO hp.1 hq.1, hp.2, hq.2]⟩
  · have e : aeval x (C a * X ^ (n + 1)) = aeval x (C a * X ^ n) * x := by
      simp [pow_succ, mul_assoc]
    have e' : (C a * X ^ (n + 1)).eval (valueImpl O x) =
        (C a * X ^ n).eval (valueImpl O x) * valueImpl O x := by
      simp [pow_succ, mul_assoc]
    rw [e, e']
    exact ⟨mul_mem h.1 hx, by rw [mulDistinct hO h.1 hx, h.2]⟩

theorem valueEqEval_6 (hO : ValueAlgebraMapCondition O) {ι : Type} [Fintype ι] {m : ℕ} {x : K} (hx : x ∈ O.1)
    (c : Fin (m + 1) → ι → F[X]) (e : Fin (m + 1) → K) (v : ι → K) (he : ∀ l, e l ∈ O.1)
    (hvImpl : ∀ i, v i ∈ O.1) :
    valueImpl O (∑ l, ∑ i, aeval x (c l i) * e l * v i) =
      ∑ l, ∑ i, (c l i).eval (valueImpl O x) * valueImpl O (e l) * valueImpl O (v i) := by
  have htermImpl : ∀ l i, aeval x (c l i) * e l * v i ∈ O.1 ∧
      valueImpl O (aeval x (c l i) * e l * v i) =
        (c l i).eval (valueImpl O x) * valueImpl O (e l) * valueImpl O (v i) := by
    intro l i
    have h1 := regAtEqMvPolynomial hO hx (c l i)
    refine ⟨mul_mem (mul_mem h1.1 (he l)) (hvImpl i), ?_⟩
    rw [mulDistinct hO (mul_mem h1.1 (he l)) (hvImpl i), mulDistinct hO h1.1 (he l), h1.2]
  have mulLeAdd : ∀ l, (∑ i, aeval x (c l i) * e l * v i) ∈ O.1 ∧
      valueImpl O (∑ i, aeval x (c l i) * e l * v i) =
        ∑ i, (c l i).eval (valueImpl O x) * valueImpl O (e l) * valueImpl O (v i) := by
    intro l
    obtain ⟨h1, h2⟩ := valueIdentity_4 hO univ _ fun i _ => (htermImpl l i).1
    exact ⟨h1, by rw [h2]; exact Finset.sum_congr rfl fun i _ => (htermImpl l i).2⟩
  obtain ⟨-, h2⟩ := valueIdentity_4 hO univ _ fun l _ => (mulLeAdd l).1
  rw [h2]
  exact Finset.sum_congr rfl fun l _ => (mulLeAdd l).2
end Values

section ZMODCondition
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem hBoundInProof_9 {x : F} {H : ℝ} (hx : x = 0 ∨ x = 1) (hH : 0 ≤ H) :
    ht x ≤ H := by
  rcases hx with rfl | rfl <;> simpa [ht, Height.logHeight₁_zero, Height.logHeight₁_one] using hH

theorem inlCondition {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : InlCondition F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : InlCondition F t y g' H' f := by
  obtain ⟨A, B, hB, hA, hBd, hasCompactSupportInProof_5, hBc, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, hBd.trans hg,
    fun i j => (hasCompactSupportInProof_5 i j).trans hH, fun j => (hBc j).trans hH, he⟩

theorem existsInlCondition {t y : K} {g : ℕ} {H : ℝ} (hg : 1 ≤ g) (hH : 0 ≤ H) : InlCondition F t y g H t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => ?_, fun j => ?_, by simp⟩
  · rw [coeff_C]
    split_ifs <;> simp [hg]
  · apply hBoundInProof_9 _ hH
    rw [coeff_C]
    split_ifs
    · rw [coeff_X]
      split_ifs <;> simp
    · simp
  · apply hBoundInProof_9 _ hH
    rw [coeff_one]
    split_ifs <;> simp

theorem inlCondition_11 {t y : K} {g : ℕ} {H : ℝ} (ht0Impl : t ≠ 0) {n : ℕ} (hn : n ≤ g)
    (hH : 0 ≤ H) : InlCondition F t y g H (t ^ n)⁻¹ := by
  refine ⟨1, X ^ n, pow_ne_zero _ X_ne_zero, ⟨by simp, fun i => ?_⟩, by simpa using hn,
    fun i j => ?_, fun j => ?_, by simp [ht0Impl]⟩
  · rw [coeff_one]
    split_ifs <;> simp
  · apply hBoundInProof_9 _ hH
    rw [coeff_one]
    split_ifs
    · rw [coeff_one]
      split_ifs <;> simp
    · simp
  · apply hBoundInProof_9 _ hH
    rw [coeff_X_pow]
    split_ifs <;> simp
end ZMODCondition

section Point
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem genIdentity_11 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {O : pointsImpl F K} (hO : ValueAlgebraMapCondition O)
    (w : AbsoluteValue F ℝ) {ν : ℝ} (hν : 1 ≤ ν) {n G₃ : ℕ} {x r : K} (hx : x ∈ O.1)
    (hxw : w (valueImpl O x) ≤ 1) (hr : r ∈ O.1) (hr0 : valueImpl O r ≠ 0) (e : Fin (𝓑.m + 1) → K)
    (he : ∀ l, e l ∈ O.1 ∧ IsNonarchimedeanCondition w G₃ (valueImpl O (e l)) (ν ^ G₃)) (gen v : Option (Fin (𝓑.m + 1)) → K)
    (hgen : ∀ i, gen i ∈ O.1 ∧ 𝓑.D (gen i) ∈ O.1 ∧ IsNonarchimedeanCondition w G₃ (valueImpl O (gen i)) (ν ^ G₃))
    (hvImpl : ∀ i, v i ∈ O.1 ∧ w (valueImpl O (v i)) = w (valueImpl O r) * w (valueImpl O (𝓑.D (gen i))))
    (hpos : ∃ i, valueImpl O (𝓑.D (gen i)) ≠ 0) (hNeInProof : ∀ i, 𝓑.D (gen i) ≠ 0 → valueImpl O (gen i) ≠ 0)
    (hSMemO : ∀ a, 𝓑.s a ∈ O.1) (hWO : ∀ a b, 𝓑.detInProof a b ∈ O.1)
    (hs : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r * 𝓑.s a = ∑ l, ∑ i, aeval x (c l i) * e l * v i)
    (hW : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ n ∧ ∀ j, w ((c l i).coeff j) ≤ ν) ∧
        r ^ 3 * 𝓑.detInProof a b = ∑ l, ∑ i, aeval x (c l i) * e l * corollariesCurves_4 v i) :
    ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsNonarchimedeanCondition w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1)) * G₃) (valueImpl O (𝓑.s a))
        (ν ^ (1 + G₃ + G₃) * w (valueImpl O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (valueImpl O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (valueImpl O (𝓑.s a)) ≤ w (valueImpl O (𝓑.D u)) ∧
          w (valueImpl O (𝓑.detInProof a b)) ≤ w (valueImpl O (𝓑.D u)) ^ 3) := by
  classical
  obtain ⟨i₀, -, hmax⟩ :=
    Finset.exists_max_image univ (fun i => w (valueImpl O (𝓑.D (gen i)))) univ_nonempty
  obtain ⟨i₁, hi₁⟩ := hpos
  have hM : 0 < w (valueImpl O (𝓑.D (gen i₀))) := lt_of_lt_of_le (w.pos hi₁) (hmax i₁ (mem_univ _))
  have hD0 : 𝓑.D (gen i₀) ≠ 0 := by
    intro h
    rw [h, iffValuationMapSubLt hO, map_zero] at hM
    exact lt_irrefl _ hM
  have hg0 := hNeInProof i₀ hD0
  have hrw : 0 < w (valueImpl O r) := w.pos hr0
  have hExpIdentity_5 : ∀ i, w (valueImpl O (v i)) ≤ w (valueImpl O r) * w (valueImpl O (𝓑.D (gen i₀))) := fun i => by
    rw [(hvImpl i).2]
    exact mul_le_mul_of_nonneg_left (hmax i (mem_univ _)) hrw.le
  have realInProof_32 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
  have hform : ∀ a, IsNonarchimedeanCondition w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((n + 1) * G₃ * 1))) (valueImpl O (𝓑.s a))
      (ν * ν ^ G₃ * w (valueImpl O (𝓑.D (gen i₀)))) := by
    intro a
    obtain ⟨c, hc, heq⟩ := hs a
    have h2 := cardEval w c (fun l => valueImpl O (e l)) (fun i => valueImpl O (v i)) hxw hν hc
      (fun l => (he l).2) hExpIdentity_5 (by positivity)
    rw [← valueEqEval_6 hO hx c e v (fun l => (he l).1) (fun i => (hvImpl i).1), ← heq,
      mulDistinct hO hr (hSMemO a), Fintype.card_option, Fintype.card_fin] at h2
    exact posMapMul w hr0 h2 (by ring)
  refine ⟨i₀, hD0, fun a => ?_, fun h1 hw => ?_⟩
  · have := mapMulDivMulCancel w (hform a) (hgen i₀).2.2 hg0 (by positivity)
    rw [← valueEqAeval_3 hO (hgen i₀).2.1 (hgen i₀).1 hg0] at this
    have hp : ν ^ (1 + G₃ + G₃) = ν * ν ^ G₃ * ν ^ G₃ := by ring
    rw [hp]
    exact this
  · subst h1
    have hEvalEqZero : w (valueImpl O (gen i₀)) ≤ 1 := by simpa using (hgen i₀).2.2.2 hw
    have hCoeffIdentity_5 : ∀ a, w (valueImpl O (𝓑.s a)) ≤ w (valueImpl O (𝓑.D (gen i₀))) := fun a => by
      simpa using (hform a).2 hw
    have hwr : ∀ a b, w (valueImpl O (𝓑.detInProof a b)) ≤ w (valueImpl O (𝓑.D (gen i₀))) ^ 3 := by
      intro a b
      obtain ⟨c, hc, heq⟩ := hW a b
      have hX : 0 ≤ w (valueImpl O r) * w (valueImpl O (𝓑.D (gen i₀))) := by positivity
      have htrImpl : ∀ i, corollariesCurves_4 v i ∈ O.1 ∧
          w (valueImpl O (corollariesCurves_4 v i)) ≤ (w (valueImpl O r) * w (valueImpl O (𝓑.D (gen i₀)))) ^ 3 := by
        intro i
        have h01Impl := mul_mem (hvImpl i.1).1 (hvImpl i.2.1).1
        refine ⟨mul_mem h01Impl (hvImpl i.2.2).1, ?_⟩
        simp only [corollariesCurves_4]
        rw [mulDistinct hO h01Impl (hvImpl i.2.2).1, mulDistinct hO (hvImpl i.1).1 (hvImpl i.2.1).1, map_mul,
          map_mul, pow_three, ← mul_assoc]
        exact mul_le_mul (mul_le_mul (hExpIdentity_5 _) (hExpIdentity_5 _) (w.nonneg _) hX) (hExpIdentity_5 _) (w.nonneg _)
          (mul_nonneg hX hX)
      have h2 := cardEval w c (fun l => valueImpl O (e l))
        (fun i => valueImpl O (corollariesCurves_4 v i)) hxw le_rfl hc (fun l => (he l).2)
        (fun i => (htrImpl i).2) (by positivity)
      rw [← valueEqEval_6 hO hx c e _ (fun l => (he l).1) (fun i => (htrImpl i).1), ← heq,
        mulDistinct hO (pow_mem hr 3) (hWO a b), valueIdentity_5 hO hr] at h2
      exact (posMapMul w (pow_ne_zero 3 hr0) h2 (B := w (valueImpl O (𝓑.D (gen i₀))) ^ 3)
        (by rw [map_pow]; ring)).2 hw
    rcases eq_or_lt_of_le hEvalEqZero with h | h
    · exact ⟨gen i₀, .inl rfl, h, rfl, fun a b => ⟨hCoeffIdentity_5 a, hwr a b⟩⟩
    · have hD1 : 𝓑.D (gen i₀ + 1) = 𝓑.D (gen i₀) := by
        rw [map_add, Derivation.map_one_eq_zero, add_zero]
      refine ⟨gen i₀ + 1, .inr rfl, ?_, hD1, fun a b => ?_⟩
      · rw [valueIdentity_2 hO (hgen i₀).1 (one_mem _), valueEqOne hO]
        exact addEqOne_29 w hw h
      · rw [hD1]
        exact ⟨hCoeffIdentity_5 a, hwr a b⟩
end Point

end Corollaries.Curves.NumberFieldFactorialCondition
